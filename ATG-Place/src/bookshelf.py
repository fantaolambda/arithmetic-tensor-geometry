"""
Official UCLA Bookshelf (.aux/.nodes/.nets/.pl/.scl) Parser for ICCAD04 / ISPD VLSI Benchmarks.
"""

from dataclasses import dataclass
import os
import numpy as np


@dataclass
class BookshelfCircuit:
    name: str
    num_nodes: int
    num_movable: int
    num_terminals: int
    num_macros: int
    num_nets: int
    num_pins: int
    # Die region [xl, xh] x [yl, yh]
    xl: float
    xh: float
    yl: float
    yh: float
    row_height: float
    # Node arrays (movable first: [0..num_movable-1], terminals: [num_movable..num_nodes-1])
    node_w: np.ndarray        # (num_nodes,) float32
    node_h: np.ndarray        # (num_nodes,) float32
    node_x: np.ndarray        # (num_nodes,) float32 (center x)
    node_y: np.ndarray        # (num_nodes,) float32 (center y)
    is_macro: np.ndarray      # (num_movable,) bool
    # Flat pin-net connectivity (only nets with degree >= 2)
    pin_node: np.ndarray      # (num_pins,) int64
    pin_net: np.ndarray       # (num_pins,) int64
    pin_dx: np.ndarray        # (num_pins,) float32 (offset from node center)
    pin_dy: np.ndarray        # (num_pins,) float32
    net_degree: np.ndarray    # (num_nets,) int32
    net_weight: np.ndarray    # (num_nets,) float32
    net_ptr: np.ndarray       # (num_nets + 1,) int64 CSR pointer into pin_node


def parse_bookshelf(bench_dir: str, name: str) -> BookshelfCircuit:
    aux_path = os.path.join(bench_dir, f"{name}.aux")
    nodes_file = nets_file = pl_file = scl_file = None
    with open(aux_path, "r", encoding="utf-8", errors="ignore") as f:
        for line in f:
            line = line.strip()
            if ":" in line:
                parts = line.split(":", 1)[1].split()
                for p in parts:
                    if p.endswith(".nodes"):
                        nodes_file = os.path.join(bench_dir, p)
                    elif p.endswith(".nets"):
                        nets_file = os.path.join(bench_dir, p)
                    elif p.endswith(".pl"):
                        pl_file = os.path.join(bench_dir, p)
                    elif p.endswith(".scl"):
                        scl_file = os.path.join(bench_dir, p)

    # 1. Parse .scl for die region and row_height
    xl, yl = float("inf"), float("inf")
    xh, yh = float("-inf"), float("-inf")
    row_height = 16.0
    cur_y = None
    cur_h = None
    with open(scl_file, "r", encoding="utf-8", errors="ignore") as f:
        for raw in f:
            s = raw.strip()
            if not s or s.startswith("#"):
                continue
            if s.startswith("Coordinate"):
                cur_y = float(s.split(":")[1].strip())
            elif s.startswith("Height"):
                cur_h = float(s.split(":")[1].strip())
                row_height = cur_h
            elif s.startswith("SubrowOrigin"):
                toks = s.replace(":", " ").split()
                # SubrowOrigin <x0> Numsites <ns>
                x0 = float(toks[1])
                ns = float(toks[3])
                if cur_y is not None and cur_h is not None:
                    xl = min(xl, x0)
                    xh = max(xh, x0 + ns)
                    yl = min(yl, cur_y)
                    yh = max(yh, cur_y + cur_h)

    # 2. Parse .nodes (separate movable vs terminal)
    mov_names, mov_w, mov_h = [], [], []
    term_names, term_w, term_h = [], [], []
    with open(nodes_file, "r", encoding="utf-8", errors="ignore") as f:
        for raw in f:
            s = raw.strip()
            if not s or s.startswith("#") or s.startswith("UCLA") or s.startswith("NumNodes") or s.startswith("NumTerminals"):
                continue
            toks = s.split()
            if len(toks) >= 3:
                nname = toks[0]
                w, h = float(toks[1]), float(toks[2])
                if len(toks) >= 4 and toks[3].startswith("terminal"):
                    term_names.append(nname)
                    term_w.append(w)
                    term_h.append(h)
                else:
                    mov_names.append(nname)
                    mov_w.append(w)
                    mov_h.append(h)

    num_mov = len(mov_names)
    num_term = len(term_names)
    num_nodes = num_mov + num_term
    name_to_id = {}
    for idx, nm in enumerate(mov_names):
        name_to_id[nm] = idx
    for idx, nm in enumerate(term_names):
        name_to_id[nm] = num_mov + idx

    node_w = np.array(mov_w + term_w, dtype=np.float32)
    node_h = np.array(mov_h + term_h, dtype=np.float32)
    is_macro = (node_h[:num_mov] > row_height * 1.5)

    # 3. Parse .pl for initial & fixed terminal coordinates (convert lower-left -> center)
    node_x = np.full(num_nodes, 0.5 * (xl + xh), dtype=np.float32)
    node_y = np.full(num_nodes, 0.5 * (yl + yh), dtype=np.float32)
    with open(pl_file, "r", encoding="utf-8", errors="ignore") as f:
        for raw in f:
            s = raw.strip()
            if not s or s.startswith("#") or s.startswith("UCLA"):
                continue
            toks = s.split()
            if len(toks) >= 3 and toks[0] in name_to_id:
                nid = name_to_id[toks[0]]
                x_ll, y_ll = float(toks[1]), float(toks[2])
                node_x[nid] = x_ll + 0.5 * node_w[nid]
                node_y[nid] = y_ll + 0.5 * node_h[nid]

    # Clamp terminals slightly inside die bounds if on boundary
    node_x[num_mov:] = np.clip(node_x[num_mov:], xl, xh)
    node_y[num_mov:] = np.clip(node_y[num_mov:], yl, yh)

    # 4. Parse .nets into CSR flat arrays
    pin_node_list = []
    pin_net_list = []
    pin_dx_list = []
    pin_dy_list = []
    net_deg_list = []
    net_ptr_list = [0]

    net_id = 0
    with open(nets_file, "r", encoding="utf-8", errors="ignore") as f:
        lines = f.readlines()

    i = 0
    n_lines = len(lines)
    while i < n_lines:
        s = lines[i].strip()
        if s.startswith("NetDegree"):
            toks = s.replace(":", " ").split()
            deg = int(toks[1])
            cur_nodes = []
            cur_dx = []
            cur_dy = []
            for k in range(1, deg + 1):
                if i + k >= n_lines:
                    break
                ps = lines[i + k].strip()
                ptoks = ps.split()
                if not ptoks:
                    continue
                nid = name_to_id.get(ptoks[0], -1)
                if nid < 0:
                    continue
                dx, dy = 0.0, 0.0
                if ":" in ps:
                    after = ps.split(":", 1)[1].split()
                    if len(after) >= 2:
                        dx, dy = float(after[0]), float(after[1])
                cur_nodes.append(nid)
                cur_dx.append(dx)
                cur_dy.append(dy)
            if len(cur_nodes) >= 2:
                pin_node_list.extend(cur_nodes)
                pin_net_list.extend([net_id] * len(cur_nodes))
                pin_dx_list.extend(cur_dx)
                pin_dy_list.extend(cur_dy)
                net_deg_list.append(len(cur_nodes))
                net_ptr_list.append(len(pin_node_list))
                net_id += 1
            i += deg + 1
        else:
            i += 1

    return BookshelfCircuit(
        name=name,
        num_nodes=num_nodes,
        num_movable=num_mov,
        num_terminals=num_term,
        num_macros=int(np.sum(is_macro)),
        num_nets=net_id,
        num_pins=len(pin_node_list),
        xl=float(xl),
        xh=float(xh),
        yl=float(yl),
        yh=float(yh),
        row_height=float(row_height),
        node_w=node_w,
        node_h=node_h,
        node_x=node_x,
        node_y=node_y,
        is_macro=is_macro,
        pin_node=np.array(pin_node_list, dtype=np.int64),
        pin_net=np.array(pin_net_list, dtype=np.int64),
        pin_dx=np.array(pin_dx_list, dtype=np.float32),
        pin_dy=np.array(pin_dy_list, dtype=np.float32),
        net_degree=np.array(net_deg_list, dtype=np.int32),
        net_weight=np.ones(net_id, dtype=np.float32),
        net_ptr=np.array(net_ptr_list, dtype=np.int64),
    )
