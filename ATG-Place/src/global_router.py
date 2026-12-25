"""
Exact Full-Net Two-Pin Trunk Decomposition for ATG-Place (Revision 4).

Decomposes 100% of nets into 2-pin trunks without net skipping or pin subsampling:
  - Degree 2: exact 2-pin segment
  - Degree 3: exact Hanan 1-Steiner median trunk (Manhattan) / 2-edge OctMST (Octilinear)
  - Degree >= 4: batched exact Prim MST over all pins (coincident pins retained as zero-length edges)
Verified by exact per-net trunk count assertion across all nets.
All edge-explicit routing negotiation is executed exclusively in `gpu_edges.py`.
"""

import math
import numpy as np
from .bookshelf import BookshelfCircuit


def extract_two_pin_trunks(circuit: BookshelfCircuit, all_x: np.ndarray, all_y: np.ndarray, metric: str = "manhattan"):
    """
    Extract exact 2-pin routing segments (x0, y0, x1, y1, net_id) for ALL nets.
    """
    px = all_x[circuit.pin_node] + circuit.pin_dx
    py = all_y[circuit.pin_node] + circuit.pin_dy
    deg = circuit.net_degree
    ptr = circuit.net_ptr
    c4 = math.sqrt(2.0) - 1.0

    xs0, ys0, xs1, ys1, nids = [], [], [], [], []

    # 1. Degree 2 nets (exact, vectorized)
    d2 = np.nonzero(deg == 2)[0]
    if d2.size > 0:
        p0 = ptr[d2]
        p1 = p0 + 1
        xs0.append(px[p0]); ys0.append(py[p0])
        xs1.append(px[p1]); ys1.append(py[p1])
        nids.append(d2)

    # 2. Degree 3 nets
    d3 = np.nonzero(deg == 3)[0]
    if d3.size > 0:
        p0 = ptr[d3]; p1 = p0 + 1; p2 = p0 + 2
        x0, x1, x2 = px[p0], px[p1], px[p2]
        y0, y1, y2 = py[p0], py[p1], py[p2]
        if metric == "manhattan":
            mx = np.median(np.stack([x0, x1, x2], axis=1), axis=1)
            my = np.median(np.stack([y0, y1, y2], axis=1), axis=1)
            xs0.extend([x0, x1, x2]); ys0.extend([y0, y1, y2])
            xs1.extend([mx, mx, mx]); ys1.extend([my, my, my])
            nids.extend([d3, d3, d3])
        else:
            d01 = np.maximum(np.abs(x1 - x0), np.abs(y1 - y0)) + c4 * np.minimum(np.abs(x1 - x0), np.abs(y1 - y0))
            d12 = np.maximum(np.abs(x2 - x1), np.abs(y2 - y1)) + c4 * np.minimum(np.abs(x2 - x1), np.abs(y2 - y1))
            d02 = np.maximum(np.abs(x2 - x0), np.abs(y2 - y0)) + c4 * np.minimum(np.abs(x2 - x0), np.abs(y2 - y0))
            drop01 = (d01 >= d12) & (d01 >= d02)
            drop12 = (~drop01) & (d12 >= d02)
            drop02 = (~drop01) & (~drop12)
            for keep, xa, ya, xb, yb in [
                (~drop01, x0, y0, x1, y1),
                (~drop12, x1, y1, x2, y2),
                (~drop02, x0, y0, x2, y2),
            ]:
                if np.any(keep):
                    xs0.append(xa[keep]); ys0.append(ya[keep])
                    xs1.append(xb[keep]); ys1.append(yb[keep])
                    nids.append(d3[keep])

    # 3. Degree >= 4 nets via batched exact Prim MST (zero pin capping, zero net skipping)
    d4 = np.nonzero(deg >= 4)[0]
    if d4.size > 0:
        for k in np.unique(deg[d4]):
            ids = d4[deg[d4] == k]
            for block in range(0, len(ids), 4096):
                sub = ids[block:block + 4096]
                ix = ptr[sub, None] + np.arange(k)[None, :]
                x, y = px[ix], py[ix]
                rows = np.arange(len(sub))
                u = np.zeros(len(sub), dtype=int)
                best = np.full(x.shape, np.inf)
                parent = np.zeros(x.shape, dtype=int)
                for _ in range(int(k) - 1):
                    dx = np.abs(x - x[rows, u, None])
                    dy = np.abs(y - y[rows, u, None])
                    dist = dx + dy if metric == "manhattan" else np.maximum(dx, dy) + c4 * np.minimum(dx, dy)
                    parent = np.where(dist < best, u[:, None], parent)
                    best = np.minimum(best, dist)
                    best[rows, u] = -np.inf
                    v = np.argmin(np.where(best < 0, np.inf, best), axis=1)
                    t = parent[rows, v]
                    xs0.append(x[rows, t]); ys0.append(y[rows, t])
                    xs1.append(x[rows, v]); ys1.append(y[rows, v])
                    nids.append(sub)
                    u = v

    counts = np.bincount(np.concatenate(nids), minlength=len(deg))
    assert np.array_equal(counts, deg - 1 + ((deg == 3) & (metric == "manhattan"))), "incomplete trunk extraction"
    return (
        np.concatenate(xs0),
        np.concatenate(ys0),
        np.concatenate(xs1),
        np.concatenate(ys1),
        np.concatenate(nids),
    )
