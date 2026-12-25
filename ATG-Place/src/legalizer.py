"""
Exact Zero-Overlap Mixed-Size VLSI Legalizer & Independent Legality Verifier for ATG-Place.

Guarantees ALL FIVE strict physical legality invariants on mixed-size (macros + standard cells)
ICCAD 2004 / ISPD Bookshelf benchmarks:
  1. Zero macro-macro overlaps (exact float64 & integer-site clearance, tol 1e-5)
  2. Zero macro-standard-cell overlaps (exact obstacle-fragmented sub-rows)
  3. Zero standard-cell-standard-cell overlaps (exact integer-site L2-optimal Abacus 1D clusters)
  4. Zero die boundary violations ([xl, xh] x [yl, yh])
  5. Zero row-alignment / site-alignment violations (exact integer lower-left coordinates ->
     exact half-integer centers, bit-exact in both float32 and float64!)
"""

import math
import numpy as np
from .bookshelf import BookshelfCircuit


def _merge_intervals(intervals: list) -> list:
    """Merge sorted/unsorted half-open intervals [a, b) into sorted disjoint intervals."""
    if not intervals:
        return []
    intervals.sort(key=lambda iv: iv[0])
    merged = [list(intervals[0])]
    for a, b in intervals[1:]:
        if a <= merged[-1][1]:
            if b > merged[-1][1]:
                merged[-1][1] = b
        else:
            merged.append([a, b])
    return merged


def _complement_intervals(xl: int, xh: int, blocked: list) -> list:
    """Return disjoint free intervals inside [xl, xh] complementing `blocked`."""
    if not blocked:
        return [(xl, xh)]
    merged = _merge_intervals(blocked)
    free = []
    cur = xl
    for a, b in merged:
        if a > cur:
            free.append((cur, a))
        if b > cur:
            cur = b
    if cur < xh:
        free.append((cur, xh))
    return free


def _legalize_macros_exact(
    xl: int,
    xh: int,
    yl: int,
    yh: int,
    rh: int,
    num_rows: int,
    gp_x: np.ndarray,
    gp_y: np.ndarray,
    mw: np.ndarray,
    mh: np.ndarray,
    mac_node_ids: np.ndarray = None,
    phase1a_iters: int = 600,
    legacy_mode: bool = False,
) -> tuple:
    """
    Two-phase minimum-displacement exact integer-site macro legalizer:
      Phase 1A: Vectorized area-weighted minimum-penetration iterative projection in float64
                (default 600 iters; stops early once overlap count reaches 0).
      Phase 1B: Strictly deterministic (-area, original_node_id) row-band free-interval placement
                with exact lexicographic (L1, L2, y, x) scoring guaranteeing 0 macro-macro overlaps
                and strict containment inside [xl, xh] x [yl, yh].
    Returns exact float64 centers (cx, cy) and integer boxes (x0, y0, x1, y1).
    """
    n_mac = len(mw)
    if n_mac == 0:
        empty_f = np.empty(0, dtype=np.float64)
        empty_i = np.empty(0, dtype=np.int64)
        return empty_f, empty_f, empty_i, empty_i, empty_i, empty_i

    w = np.rint(mw).astype(np.int64)
    h = np.rint(mh).astype(np.int64)
    area = (w * h).astype(np.float64)

    # Phase 1A: Iterative minimum-penetration projection in float64
    cx = np.clip(gp_x.astype(np.float64), xl + 0.5 * w, xh - 0.5 * w)
    cy = np.clip(gp_y.astype(np.float64), yl + 0.5 * h, yh - 0.5 * h)
    hw = 0.5 * w
    hh = 0.5 * h
    inv_w = 1.0 / np.maximum(np.sqrt(area), 1.0)
    gp_cx = cx.copy()
    gp_cy = cy.copy()
    max_p1a = 250 if legacy_mode else phase1a_iters

    for it in range(max_p1a):
        dx = cx[:, None] - cx[None, :]
        dy = cy[:, None] - cy[None, :]
        ox = (hw[:, None] + hw[None, :]) - np.abs(dx)
        oy = (hh[:, None] + hh[None, :]) - np.abs(dy)
        ov_mask = np.triu((ox > 1e-6) & (oy > 1e-6), k=1)
        ii, jj = np.nonzero(ov_mask)
        if ii.size == 0:
            break

        ox_p = ox[ii, jj]
        oy_p = oy[ii, jj]
        push_x = ox_p <= oy_p
        wi = inv_w[ii]
        wj = inv_w[jj]
        wsum = wi + wj
        fi = wi / wsum
        fj = wj / wsum

        step_scale = 0.55 if it < (160 if legacy_mode else 200) else 0.85
        sx = np.where(dx[ii, jj] >= 0.0, 1.0, -1.0)
        sy = np.where(dy[ii, jj] >= 0.0, 1.0, -1.0)
        zero_dx = np.abs(dx[ii, jj]) < 1e-9
        zero_dy = np.abs(dy[ii, jj]) < 1e-9
        sx = np.where(zero_dx, np.where((ii + jj) % 2 == 0, 1.0, -1.0), sx)
        sy = np.where(zero_dy, np.where((ii + jj) % 2 == 0, 1.0, -1.0), sy)

        shift_x = np.where(push_x, step_scale * (ox_p + 0.5), 0.0)
        shift_y = np.where(~push_x, step_scale * (oy_p + 0.5), 0.0)

        acc_x = np.zeros(n_mac, dtype=np.float64)
        acc_y = np.zeros(n_mac, dtype=np.float64)
        cnt = np.zeros(n_mac, dtype=np.float64)
        np.add.at(acc_x, ii, sx * shift_x * fi)
        np.add.at(acc_x, jj, -sx * shift_x * fj)
        np.add.at(acc_y, ii, sy * shift_y * fi)
        np.add.at(acc_y, jj, -sy * shift_y * fj)
        np.add.at(cnt, ii, 1.0)
        np.add.at(cnt, jj, 1.0)
        nz = cnt > 0
        cx[nz] += acc_x[nz] / np.maximum(1.0, np.sqrt(cnt[nz]))
        cy[nz] += acc_y[nz] / np.maximum(1.0, np.sqrt(cnt[nz]))
        if it < 120:
            pull = 0.03 * (1.0 - it / 120.0)
            cx += pull * (gp_cx - cx)
            cy += pull * (gp_cy - cy)
        cx = np.clip(cx, xl + hw, xh - hw)
        cy = np.clip(cy, yl + hh, yh - hh)

    # Phase 1B: Strictly deterministic (-area, original_node_id) integer-site placement
    if mac_node_ids is None:
        mac_node_ids = np.arange(n_mac, dtype=np.int64)
    order = sorted(range(n_mac), key=lambda k: (-int(w[k] * h[k]), int(mac_node_ids[k])))
    placed_x0 = np.empty(n_mac, dtype=np.int64)
    placed_y0 = np.empty(n_mac, dtype=np.int64)
    placed_x1 = np.empty(n_mac, dtype=np.int64)
    placed_y1 = np.empty(n_mac, dtype=np.int64)
    n_placed = 0

    out_x0 = np.zeros(n_mac, dtype=np.int64)
    out_y0 = np.zeros(n_mac, dtype=np.int64)

    for idx in order:
        wi = int(w[idx])
        hi = int(h[idx])
        tx0 = float(cx[idx] - 0.5 * wi)
        ty0 = float(cy[idx] - 0.5 * hi)
        gx0 = float(gp_x[idx] - 0.5 * wi)
        gy0 = float(gp_y[idx] - 0.5 * hi)
        # In revision4 (legacy_mode=False), resolve residual conflicts around the coordinated Phase-1A
        # neighborhood (tx0, ty0) with deterministic lexicographic (L1, L2, y, x) tie-breaking.
        ref_x0 = gx0 if legacy_mode else tx0
        ref_y0 = gy0 if legacy_mode else ty0

        max_row = max(0, (yh - hi - yl) // rh)
        r_pref = int(round((ty0 - yl) / rh))
        r_pref = max(0, min(max_row, r_pref))
        cand_x0 = max(xl, min(xh - wi, int(round(tx0))))
        cand_y0 = yl + r_pref * rh

        if n_placed == 0:
            best_x0, best_y0 = cand_x0, cand_y0
        else:
            px0 = placed_x0[:n_placed]
            py0 = placed_y0[:n_placed]
            px1 = placed_x1[:n_placed]
            py1 = placed_y1[:n_placed]
            ov = (cand_x0 < px1) & (cand_x0 + wi > px0) & (cand_y0 < py1) & (cand_y0 + hi > py0)
            if not np.any(ov):
                best_x0, best_y0 = cand_x0, cand_y0
            else:
                best_key = None
                best_x0, best_y0 = None, None
                cand_ys = [yl + r * rh for r in range(max_row + 1)]
                if yl + max_row * rh != yh - hi and yh - hi >= yl:
                    cand_ys.append(yh - hi)
                cand_ys.sort(key=lambda yv: (abs(yv - ref_y0), yv))

                for yv in cand_ys:
                    dy_cost = abs(yv - ref_y0)
                    if best_key is not None and dy_cost > best_key[0] + 1e-12:
                        break
                    y_hit = (yv < py1) & (yv + hi > py0)
                    if not np.any(y_hit):
                        xv = max(xl, min(xh - wi, int(round(ref_x0))))
                        dx_cost = abs(xv - ref_x0)
                        key = (dx_cost + dy_cost, dx_cost * dx_cost + dy_cost * dy_cost, yv, xv)
                        if best_key is None or key < best_key:
                            best_key = key
                            best_x0, best_y0 = xv, yv
                    else:
                        hit_idx = np.nonzero(y_hit)[0]
                        blocked = [(int(px0[k]), int(px1[k])) for k in hit_idx]
                        free_segs = _complement_intervals(xl, xh, blocked)
                        for fl, fr in free_segs:
                            if fr - fl >= wi:
                                xv = max(fl, min(fr - wi, int(round(ref_x0))))
                                dx_cost = abs(xv - ref_x0)
                                key = (dx_cost + dy_cost, dx_cost * dx_cost + dy_cost * dy_cost, yv, xv)
                                if best_key is None or key < best_key:
                                    best_key = key
                                    best_x0, best_y0 = xv, yv

                if best_x0 is None:
                    extra_ys = sorted(set(
                        [yl, yh - hi]
                        + [int(v) for v in py1 if yl <= int(v) <= yh - hi]
                        + [int(v) - hi for v in py0 if yl <= int(v) - hi <= yh - hi]
                    ))
                    for yv in extra_ys:
                        y_hit = (yv < py1) & (yv + hi > py0)
                        blocked = [(int(px0[k]), int(px1[k])) for k in np.nonzero(y_hit)[0]]
                        for fl, fr in _complement_intervals(xl, xh, blocked):
                            if fr - fl >= wi:
                                xv = max(fl, min(fr - wi, int(round(ref_x0))))
                                dx_cost = abs(xv - ref_x0)
                                dy_cost = abs(yv - ref_y0)
                                key = (dx_cost + dy_cost, dx_cost * dx_cost + dy_cost * dy_cost, yv, xv)
                                if best_key is None or key < best_key:
                                    best_key = key
                                    best_x0, best_y0 = xv, yv

                if best_x0 is None:
                    raise RuntimeError(f"Macro {idx} ({wi}x{hi}) could not find a legal zero-overlap site in [{xl},{xh}]x[{yl},{yh}]!")

        out_x0[idx] = best_x0
        out_y0[idx] = best_y0
        placed_x0[n_placed] = best_x0
        placed_y0[n_placed] = best_y0
        placed_x1[n_placed] = best_x0 + wi
        placed_y1[n_placed] = best_y0 + hi
        n_placed += 1

    final_cx = out_x0.astype(np.float64) + 0.5 * w.astype(np.float64)
    final_cy = out_y0.astype(np.float64) + 0.5 * h.astype(np.float64)
    return final_cx, final_cy, out_x0, out_y0, out_x0 + w, out_y0 + h


def _abacus_pack_subrow_integer(seg_l: int, seg_r: int, cells: np.ndarray, gx: np.ndarray, cw: np.ndarray) -> np.ndarray:
    """
    Exact integer-site L2-optimal Abacus 1D packing of `cells` inside [seg_l, seg_r].
    Precondition: sum(cw) <= seg_r - seg_l (strictly enforced by capacity-aware assignment).
    Returns exact integer lower-left x0 for each cell in `cells` order.
    """
    n = len(cells)
    ord_x = np.argsort(gx, kind="stable")
    gx_s = gx[ord_x]
    cw_s = cw[ord_x]

    # Abacus clusters: [x_start_int, total_w_int, count_float, sum_q_float, k_start, k_end]
    clusters = []
    for k in range(n):
        wk = int(cw_s[k])
        t_left = float(gx_s[k] - 0.5 * wk)
        c_x = max(seg_l, min(seg_r - wk, int(round(t_left))))
        clusters.append([c_x, wk, 1.0, t_left, k, k + 1])
        while len(clusters) >= 2 and clusters[-2][0] + clusters[-2][1] > clusters[-1][0]:
            c_prev = clusters[-2]
            c_curr = clusters.pop()
            c_prev[3] += c_curr[3] - c_curr[2] * c_prev[1]
            c_prev[2] += c_curr[2]
            c_prev[1] += c_curr[1]
            c_prev[5] = c_curr[5]
            opt_x = int(round(c_prev[3] / c_prev[2]))
            c_prev[0] = max(seg_l, min(seg_r - c_prev[1], opt_x))

    # Final safety pass if integer rounding caused rightmost cluster to touch or push left
    for i in range(len(clusters) - 1, 0, -1):
        if clusters[i - 1][0] + clusters[i - 1][1] > clusters[i][0]:
            clusters[i - 1][0] = clusters[i][0] - clusters[i - 1][1]
    if clusters and clusters[0][0] < seg_l:
        cur = seg_l
        for cl in clusters:
            if cl[0] < cur:
                cl[0] = cur
            cur = cl[0] + cl[1]

    out_x0_sorted = np.empty(n, dtype=np.int64)
    for cl in clusters:
        cur_x = cl[0]
        for k in range(cl[4], cl[5]):
            out_x0_sorted[k] = cur_x
            cur_x += int(cw_s[k])

    out_x0 = np.empty(n, dtype=np.int64)
    out_x0[ord_x] = out_x0_sorted
    return out_x0


def legalize_macros_only(
    circuit: BookshelfCircuit,
    mov_x: np.ndarray,
    mov_y: np.ndarray,
    legacy_mode: bool = False,
) -> tuple:
    """
    Stage 1 of mixed-size legalization:
    Legalize ONLY the movable macros to exact integer sites with 0 macro-macro overlaps
    and strict die containment. Returns (mac_cx, mac_cy, mx0, my0, mx1, my1).
    """
    num_mov = circuit.num_movable
    xl = int(round(circuit.xl)); xh = int(round(circuit.xh))
    yl = int(round(circuit.yl)); yh = int(round(circuit.yh))
    rh = int(round(circuit.row_height))
    num_rows = max(1, (yh - yl) // rh)
    mac_idx = np.nonzero(circuit.is_macro)[0]
    w_all = circuit.node_w[:num_mov].astype(np.float64)
    h_all = circuit.node_h[:num_mov].astype(np.float64)
    if mac_idx.size == 0:
        empty = np.empty(0, dtype=np.int64)
        return np.empty(0, dtype=np.float64), np.empty(0, dtype=np.float64), empty, empty, empty, empty
    return _legalize_macros_exact(
        xl, xh, yl, yh, rh, num_rows,
        mov_x[mac_idx], mov_y[mac_idx], w_all[mac_idx], h_all[mac_idx],
        mac_node_ids=mac_idx,
        phase1a_iters=600,
        legacy_mode=legacy_mode,
    )


def _trial_abacus_left(fl: int, fr: int, clusters: list, tx: float, wc: int) -> int:
    """
    O(1)-amortized non-mutating Spindler ISPD 2008 Abacus trial collapse:
    Returns the exact integer lower-left x0 that a cell of width `wc` (target left `tx`)
    will occupy after merging with existing clusters in segment `[fl, fr]`.
    """
    c_w = wc
    c_n = 1.0
    c_q = tx
    c_x = max(fl, min(fr - c_w, int(round(tx))))
    idx = len(clusters) - 1
    while idx >= 0 and clusters[idx][0] + clusters[idx][1] > c_x:
        prev = clusters[idx]
        c_q = prev[3] + c_q - c_n * prev[1]
        c_n = prev[2] + c_n
        c_w = prev[1] + c_w
        c_x = max(fl, min(fr - c_w, int(round(c_q / c_n))))
        idx -= 1
    return c_x + c_w - wc


def _commit_abacus_cell(fl: int, fr: int, clusters: list, loc_i: int, tx: float, wc: int) -> None:
    """
    Commit cell `loc_i` (width `wc`, target left `tx`) into segment `[fl, fr]`'s live
    Abacus cluster stack, collapsing overlapping clusters to exact L2-optimal integer x.
    Each cluster: [x_start_int, total_w_int, count_float, sum_q_float, cell_list]
    """
    c_x = max(fl, min(fr - wc, int(round(tx))))
    clusters.append([c_x, wc, 1.0, tx, [(loc_i, wc)]])
    while len(clusters) >= 2 and clusters[-2][0] + clusters[-2][1] > clusters[-1][0]:
        c_prev = clusters[-2]
        c_curr = clusters.pop()
        c_prev[3] += c_curr[3] - c_curr[2] * c_prev[1]
        c_prev[2] += c_curr[2]
        c_prev[1] += c_curr[1]
        c_prev[4].extend(c_curr[4])
        c_prev[0] = max(fl, min(fr - c_prev[1], int(round(c_prev[3] / c_prev[2]))))


def legalize_std_cells_around_macros(
    circuit: BookshelfCircuit,
    std_x: np.ndarray,
    std_y: np.ndarray,
    mac_cx: np.ndarray,
    mac_cy: np.ndarray,
    mx0: np.ndarray,
    my0: np.ndarray,
    mx1: np.ndarray,
    my1: np.ndarray,
) -> tuple:
    """
    Stage 3 of ePlace-MS / DREAMPlace-MS mixed-size legalization:
    True Spindler ISPD 2008 Obstacle-Aware Abacus (exact integer-site live cluster-stack
    row/sub-row selection minimizing true L2 displacement around frozen zero-overlap macros),
    followed by the independent 5-invariant strict legality verifier!
    """
    num_mov = circuit.num_movable
    xl = int(round(circuit.xl)); xh = int(round(circuit.xh))
    yl = int(round(circuit.yl)); yh = int(round(circuit.yh))
    rh = int(round(circuit.row_height))
    num_rows = max(1, (yh - yl) // rh)

    w_all = circuit.node_w[:num_mov].astype(np.float64)
    is_mac = circuit.is_macro
    mac_idx = np.nonzero(is_mac)[0]
    std_idx = np.nonzero(~is_mac)[0]

    lx = np.zeros(num_mov, dtype=np.float64)
    ly = np.zeros(num_mov, dtype=np.float64)
    if mac_idx.size > 0:
        lx[mac_idx] = mac_cx
        ly[mac_idx] = mac_cy

    row_segs = []
    seg_meta = []      # [r, fl, fr, rem_w]
    seg_clusters = []  # live Abacus cluster stack per segment
    for r in range(num_rows):
        yr0 = yl + r * rh
        yr1 = yr0 + rh
        if mac_idx.size > 0:
            hit = (my0 < yr1) & (my1 > yr0)
            blocked = [(int(mx0[k]), int(mx1[k])) for k in np.nonzero(hit)[0]]
        else:
            blocked = []
        free = _complement_intervals(xl, xh, blocked)
        r_list = []
        for fl, fr in free:
            if fr > fl:
                sid = len(seg_meta)
                seg_meta.append([r, fl, fr, fr - fl])
                seg_clusters.append([])
                r_list.append(sid)
        row_segs.append(r_list)

    std_w = np.rint(w_all[std_idx]).astype(np.int64)
    std_gx = std_x.astype(np.float64)
    std_gy = std_y.astype(np.float64)

    row_max_rem = np.array(
        [max((seg_meta[sid][3] for sid in row_segs[r]), default=0) for r in range(num_rows)],
        dtype=np.int64,
    )
    row_yc = yl + (np.arange(num_rows, dtype=np.float64) + 0.5) * rh

    # True Abacus ordering: strictly left-to-right by x-coordinate!
    assign_order = np.argsort(std_gx, kind="stable")
    for loc_i in assign_order:
        wc = int(std_w[loc_i])
        gx = float(std_gx[loc_i])
        gy = float(std_gy[loc_i])
        tx = gx - 0.5 * wc
        r0 = max(0, min(num_rows - 1, int(math.floor((gy - yl) / rh))))

        best_sid = -1
        best_cost_sq = float("inf")
        max_dr = max(r0, num_rows - 1 - r0)
        for dr in range(max_dr + 1):
            if dr > 0:
                min_dy = (dr - 0.5) * rh
                if min_dy * min_dy >= best_cost_sq:
                    break  # Exact L2 branch-and-bound pruning!
            candidates_r = (r0,) if dr == 0 else (
                ([r0 - dr] if r0 - dr >= 0 else []) + ([r0 + dr] if r0 + dr < num_rows else [])
            )
            for r in candidates_r:
                if row_max_rem[r] < wc:
                    continue
                dy = row_yc[r] - gy
                dy2 = dy * dy
                if dy2 >= best_cost_sq:
                    continue
                for sid in row_segs[r]:
                    meta = seg_meta[sid]
                    if meta[3] < wc:
                        continue
                    fl, fr = meta[1], meta[2]
                    # Quick horizontal lower-bound prune before cluster trial
                    if tx < fl:
                        min_dx = fl - tx
                        if dy2 + min_dx * min_dx >= best_cost_sq:
                            continue
                    elif tx > fr - wc:
                        min_dx = tx - (fr - wc)
                        if dy2 + min_dx * min_dx >= best_cost_sq:
                            continue
                    # Exact live Abacus trial placement (accounts for existing cluster push!)
                    x_placed = _trial_abacus_left(fl, fr, seg_clusters[sid], tx, wc)
                    dx = (x_placed + 0.5 * wc) - gx
                    cost_sq = dy2 + dx * dx
                    if cost_sq < best_cost_sq:
                        best_cost_sq = cost_sq
                        best_sid = sid

        if best_sid < 0:
            raise RuntimeError(f"Standard cell {int(std_idx[loc_i])} (w={wc}) failed sub-row assignment.")
        meta = seg_meta[best_sid]
        meta[3] -= wc
        _commit_abacus_cell(meta[1], meta[2], seg_clusters[best_sid], int(loc_i), tx, wc)
        r_chosen = meta[0]
        if meta[3] + wc == row_max_rem[r_chosen]:
            row_max_rem[r_chosen] = max((seg_meta[s][3] for s in row_segs[r_chosen]), default=0)

    # Final safety pass & write back exact half-integer centers from each segment's clusters
    for sid, clusters in enumerate(seg_clusters):
        if not clusters:
            continue
        r, fl, fr, _ = seg_meta[sid]
        # Guarantee zero rounding touch between adjacent clusters & strict containment in [fl, fr]
        for i in range(len(clusters) - 1, 0, -1):
            if clusters[i - 1][0] + clusters[i - 1][1] > clusters[i][0]:
                clusters[i - 1][0] = clusters[i][0] - clusters[i - 1][1]
        if clusters[0][0] < fl:
            cur = fl
            for cl in clusters:
                if cl[0] < cur:
                    cl[0] = cur
                cur = cl[0] + cl[1]
        yc = yl + (r + 0.5) * rh
        for cl in clusters:
            cur_x = cl[0]
            for loc_i, wk in cl[4]:
                gid = std_idx[loc_i]
                lx[gid] = cur_x + 0.5 * wk
                ly[gid] = yc
                cur_x += wk

    report = verify_strict_legality(circuit, lx, ly)
    if not report["is_strictly_legal"]:
        raise AssertionError(f"Legality check FAILED on {circuit.name}: {report}")
    return lx, ly, report


def legalize_mixed_size_exact(circuit: BookshelfCircuit, mov_x: np.ndarray, mov_y: np.ndarray) -> tuple:
    """Convenience single-call wrapper (macro LG + std-cell LG without intermediate GP refinement)."""
    mac_cx, mac_cy, mx0, my0, mx1, my1 = legalize_macros_only(circuit, mov_x, mov_y)
    std_idx = np.nonzero(~circuit.is_macro)[0]
    return legalize_std_cells_around_macros(
        circuit, mov_x[std_idx], mov_y[std_idx], mac_cx, mac_cy, mx0, my0, mx1, my1,
    )


def verify_strict_legality(circuit: BookshelfCircuit, lx: np.ndarray, ly: np.ndarray, tol: float = 1e-5) -> dict:
    """
    Independent strict legality verifier checking ALL 5 physical invariants at tolerance `tol`:
      1. Macro-macro overlaps (exact O(N_mac^2) pairwise check matching review_checks.py!)
      2. Standard-cell-standard-cell overlaps (per-row sweep across all rows)
      3. Macro-standard-cell overlaps (exact row-band intersection check)
      4. Die boundary violations (all movable nodes strictly inside [xl, xh] x [yl, yh])
      5. Row-alignment violations (all standard cells centered on valid rows)
    """
    num_mov = circuit.num_movable
    x = lx[:num_mov].astype(np.float64)
    y = ly[:num_mov].astype(np.float64)
    w = circuit.node_w[:num_mov].astype(np.float64)
    h = circuit.node_h[:num_mov].astype(np.float64)
    is_mac = circuit.is_macro
    mac_idx = np.nonzero(is_mac)[0]
    std_idx = np.nonzero(~is_mac)[0]

    # 1. Die boundary check
    x0 = x - 0.5 * w
    x1 = x + 0.5 * w
    y0 = y - 0.5 * h
    y1 = y + 0.5 * h
    bound_viol = int(np.sum(
        (x0 < circuit.xl - tol) | (x1 > circuit.xh + tol) | (y0 < circuit.yl - tol) | (y1 > circuit.yh + tol)
    ))

    # 2. Macro-macro pairwise overlap (exact formula from review_checks.py)
    mac_mac_ov = 0
    if mac_idx.size > 1:
        mx, my, mw, mh = x[mac_idx], y[mac_idx], w[mac_idx], h[mac_idx]
        ov_x = 0.5 * (mw[:, None] + mw[None, :]) - np.abs(mx[:, None] - mx[None, :]) > tol
        ov_y = 0.5 * (mh[:, None] + mh[None, :]) - np.abs(my[:, None] - my[None, :]) > tol
        mac_mac_ov = int(np.triu(ov_x & ov_y, k=1).sum())

    # 3. Row alignment + std-std overlap per row
    rh = float(circuit.row_height)
    num_rows = max(1, int(round((circuit.yh - circuit.yl) / rh)))
    sy = y[std_idx]
    row_f = (sy - circuit.yl) / rh - 0.5
    row_id = np.rint(row_f).astype(np.int64)
    row_align_viol = int(np.sum(
        (np.abs(row_f - row_id) * rh > tol) | (row_id < 0) | (row_id >= num_rows)
    ))

    std_std_ov = 0
    order_by_row = np.argsort(row_id, kind="stable")
    s_rows = row_id[order_by_row]
    s_cells = std_idx[order_by_row]
    starts = np.searchsorted(s_rows, np.arange(num_rows), side="left")
    ends = np.searchsorted(s_rows, np.arange(num_rows), side="right")

    for r in range(num_rows):
        a, b = int(starts[r]), int(ends[r])
        if b - a <= 1:
            continue
        cells_r = s_cells[a:b]
        ord_x = np.argsort(x0[cells_r])
        c_ord = cells_r[ord_x]
        # Any overlap among adjacent sorted cells in row r
        std_std_ov += int(np.sum(x1[c_ord[:-1]] - x0[c_ord[1:]] > tol))

    # 4. Macro-std overlap check (for each macro, inspect every intersecting row)
    mac_std_ov = 0
    if mac_idx.size > 0 and std_idx.size > 0:
        for m in mac_idx:
            my0_m, my1_m = y0[m], y1[m]
            mx0_m, mx1_m = x0[m], x1[m]
            r_lo = max(0, int(math.floor((my0_m - circuit.yl) / rh)))
            r_hi = min(num_rows - 1, int(math.ceil((my1_m - circuit.yl) / rh)))
            for r in range(r_lo, r_hi + 1):
                a, b = int(starts[r]), int(ends[r])
                if a >= b:
                    continue
                cr = s_cells[a:b]
                ov_y = (y1[cr] > my0_m + tol) & (y0[cr] < my1_m - tol)
                ov_x = (x1[cr] > mx0_m + tol) & (x0[cr] < mx1_m - tol)
                mac_std_ov += int(np.sum(ov_x & ov_y))

    is_legal = (mac_mac_ov == 0) and (std_std_ov == 0) and (mac_std_ov == 0) and (bound_viol == 0) and (row_align_viol == 0)
    return {
        "is_strictly_legal": is_legal,
        "macro_macro_overlaps": mac_mac_ov,
        "std_std_overlaps": std_std_ov,
        "macro_std_overlaps": mac_std_ov,
        "boundary_violations": bound_viol,
        "row_alignment_violations": row_align_viol,
    }
