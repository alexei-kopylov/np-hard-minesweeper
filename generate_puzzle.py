#!/usr/bin/env python3
"""
Generates and independently verifies the 37x42 single-click-solvable Open Cube
2-in-4 SAT Minesweeper puzzle, then exports it to puzzle.js for the browser game.

Properties guaranteed by the independent verifier:
  1. Board starts 100% covered with a single marked starting cell at (0, 0).
  2. Clicking (0, 0) + purely local human Minesweeper deductions (0-flood,
     single-clue, and pairwise subset / 1-2 overlap) deterministically opens
     100% of non-wire safe cells (including all 5 openable 2-in-4 gates),
     flags 100% of insulation mines, and leaks 0 wire/variable cells.
  3. An independent exact raw-board backtracking solver (zero circuit knowledge)
     confirms exactly 2 local mine configurations (differing in global mine
     count) and 1 unique global solution.
  4. Strictly minimal (dropping any gate yields >= 2 solutions even with the
     global mine count), CNF unit propagation forces 0/8 vars, and 1-variable
     lookahead + UP forces 0/8 vars.
"""

import json
from collections import deque
from itertools import combinations, product
from pathlib import Path


class SingleClickOpenCube:
    def __init__(self, s_init=(0, 0, 0, 0, 0, 0, 0, 0)):
        self.dy_N, self.dy_S = 7, 13
        self.dx_W, self.dx_E = 7, 10
        self.pad_N, self.pad_S = 8, 8
        self.pad_W, self.pad_E = 12, 12
        self.H = self.pad_N + self.dy_N + self.dy_S + 1 + self.pad_S  # 37
        self.W = self.pad_W + self.dx_W + self.dx_E + 1 + self.pad_E  # 42
        self.r_top = self.pad_N
        self.r0 = self.pad_N + self.dy_N
        self.r_bot = self.r0 + self.dy_S
        self.c_left = self.pad_W
        self.c0 = self.pad_W + self.dx_W
        self.c_right = self.c0 + self.dx_E
        self.start_cell = (0, 0)
        self.g = [['.' for _ in range(self.W)] for _ in range(self.H)]

        # Openable 3-mine 2-in-4 gates: one diagonal is uncovered (U = 2)
        # facing a 0-pocket, with the two adjacent wires entering as 'P' pairs.
        self.gates = [
            (self.r0, self.c0, (-1, -1)),
            (self.r_top, self.c_right, (1, -1)),
            (self.r_bot, self.c_right, (-1, -1)),
            (self.r_bot, self.c_left, (-1, 1)),
            (self.r_top, self.c_left, (1, 1)),
        ]
        for gr, gc, (ur, uc) in self.gates:
            for dr in (-1, 1):
                for dc in (-1, 1):
                    if (dr, dc) != (ur, uc):
                        self.put(gr + dr, gc + dc, 'M')

        self.place_inner_splitter_straight(0, 0, s_init[0], 'PP', 'PPP')
        self.place_inner_splitter_straight(1, 1, s_init[1], 'PP', 'PPPP')
        self.place_x2_staircase_splitter(2, s_init[2])
        self.place_inner_splitter_straight(3, 3, s_init[3], 'PPPP', 'PP')
        self.place_outer_u_straight(4, 0, s_init[4], 'PPPPSP')
        self.place_outer_u_staircase(5, 1, s_init[5], 'PPPSP')
        self.place_outer_u_straight(6, 2, s_init[6], 'PPPPSP')
        self.place_outer_u_staircase(7, 3, s_init[7], 'PPPSP')

    def put(self, r, c, val):
        assert 0 <= r < self.H and 0 <= c < self.W, f"OOB {(r, c)}"
        cur = self.g[r][c]
        assert cur == '.' or cur == val, f"Collision at {(r, c)}: {cur} vs {val}"
        self.g[r][c] = val

    def place_wire(self, r, c, dr, dc, blocks, var, s):
        pr, pc = -dc, dr
        for bi, b in enumerate(blocks):
            if bi > 0:
                r += dr
                c += dc
                s = 1 - s
            if b == 'P':
                self.put(r, c, (var, s))
                r += dr
                c += dc
                s = 1 - s
                self.put(r, c, (var, s))
                er, ec, es = r, c, s
                r += dr
                c += dc
            elif b == 'S':
                self.put(r, c, (var, s))
                self.put(r + pr, c + pc, 'M')
                self.put(r - pr, c - pc, 'M')
                er, ec, es = r, c, s
                r += dr
                c += dc
        return er, ec, es

    def place_turn(self, tr, tc, in_dr, in_dc, out_dr, out_dc):
        self.put(tr + in_dr, tc + in_dc, 'M')
        self.put(tr - out_dr, tc - out_dc, 'M')

    def place_inner_splitter_straight(self, var, dir_idx, s_c0, left_blocks, right_blocks):
        dr, dc = [(-1, 0), (0, 1), (1, 0), (0, -1)][dir_idx]
        ldr, ldc = -dc, dr
        rdr, rdc = dc, -dr
        stem_dist = [self.dy_N, self.dx_E, self.dy_S, self.dx_W][dir_idx]

        def ps(d, p, val):
            self.put(self.r0 + d * dr + p * rdr, self.c0 + d * dc + p * rdc, val)

        ps(stem_dist, -1, 'M')
        ps(stem_dist, 0, 'M')
        ps(stem_dist, 1, 'M')
        ps(stem_dist + 1, -1, 'M')
        ps(stem_dist + 1, 1, 'M')

        if stem_dist == 7:
            ps(1, 0, (var, s_c0))
            ps(2, 0, (var, 1 - s_c0))
            ps(4, 0, (var, s_c0))
            ps(5, 0, (var, 1 - s_c0))
            ps(6, 0, 'M')
            bs = s_c0
        elif stem_dist == 10:
            ps(1, 0, (var, s_c0))
            ps(2, 0, (var, 1 - s_c0))
            ps(4, 0, (var, s_c0))
            ps(5, 0, (var, 1 - s_c0))
            ps(7, 0, (var, s_c0))
            ps(8, 0, (var, 1 - s_c0))
            ps(9, 0, 'M')
            bs = s_c0
        else:
            raise ValueError(f"Unsupported stem_dist: {stem_dist}")

        self.place_wire(
            self.r0 + stem_dist * dr + 2 * ldr,
            self.c0 + stem_dist * dc + 2 * ldc,
            ldr, ldc, left_blocks, var, bs,
        )
        self.place_wire(
            self.r0 + stem_dist * dr + 2 * rdr,
            self.c0 + stem_dist * dc + 2 * rdc,
            rdr, rdc, right_blocks, var, bs,
        )

    def place_x2_staircase_splitter(self, var, s_c0):
        # Monotonic South-East P-[T]-S staircase flipping stem parity (st2 = 1)
        r0, c0 = self.r0, self.c0
        s = s_c0
        _, _, s = self.place_wire(r0 + 1, c0, 1, 0, 'P', var, s)
        self.place_turn(r0 + 3, c0, 1, 0, 0, 1)
        _, _, s = self.place_wire(r0 + 3, c0 + 1, 0, 1, 'S', var, 1 - s)
        self.place_turn(r0 + 3, c0 + 2, 0, 1, 1, 0)
        _, _, s = self.place_wire(r0 + 4, c0 + 2, 1, 0, 'P', var, 1 - s)
        self.place_turn(r0 + 6, c0 + 2, 1, 0, 0, 1)
        _, _, s = self.place_wire(r0 + 6, c0 + 3, 0, 1, 'S', var, 1 - s)
        self.place_turn(r0 + 6, c0 + 4, 0, 1, 1, 0)
        _, _, s = self.place_wire(r0 + 7, c0 + 4, 1, 0, 'P', var, 1 - s)
        self.place_turn(r0 + 9, c0 + 4, 1, 0, 0, 1)
        _, _, s = self.place_wire(r0 + 9, c0 + 5, 0, 1, 'S', var, 1 - s)
        self.place_turn(r0 + 9, c0 + 6, 0, 1, 1, 0)
        _, _, s = self.place_wire(r0 + 10, c0 + 6, 1, 0, 'P', var, 1 - s)
        assert s == s_c0

        sr, sc = r0 + 13, c0 + 6
        self.put(sr - 1, sc, 'M')
        self.put(sr, sc - 1, 'M')
        self.put(sr, sc, 'M')
        self.put(sr, sc + 1, 'M')
        self.put(sr + 1, sc - 1, 'M')
        self.put(sr + 1, sc + 1, 'M')

        bs = 1 - s
        self.place_wire(sr, sc + 2, 0, 1, 'P', var, bs)
        self.place_wire(sr, sc - 2, 0, -1, 'PPPP', var, bs)

    def place_outer_u_straight(self, var, side_idx, s_start, mid_blocks):
        cfg = [
            (self.r_top, self.c_left, self.r_top, self.c_right, -1, 0, 0, 1),
            (self.r_top, self.c_right, self.r_bot, self.c_right, 0, 1, 1, 0),
            (self.r_bot, self.c_right, self.r_bot, self.c_left, 1, 0, 0, -1),
            (self.r_bot, self.c_left, self.r_top, self.c_left, 0, -1, -1, 0),
        ]
        r1, c1, r2, c2, odr, odc, adr, adc = cfg[side_idx]
        self.put(r1 + odr, c1 + odc, (var, s_start))
        self.put(r1 + 3 * odr, c1 + 3 * odc, (var, 1 - s_start))
        self.put(r1 + 4 * odr, c1 + 4 * odc, (var, s_start))
        t1r, t1c = r1 + 5 * odr, c1 + 5 * odc
        self.place_turn(t1r, t1c, odr, odc, adr, adc)
        t2r, t2c = r2 + 5 * odr, c2 + 5 * odc
        self.place_turn(t2r, t2c, adr, adc, -odr, -odc)
        er, ec, sm = self.place_wire(
            t1r + adr, t1c + adc, adr, adc, mid_blocks, var, 1 - s_start
        )
        assert (er + adr, ec + adc) == (t2r, t2c)
        s2 = 1 - sm
        self.put(r2 + 4 * odr, c2 + 4 * odc, (var, s2))
        self.put(r2 + 3 * odr, c2 + 3 * odc, (var, 1 - s2))
        self.put(r2 + odr, c2 + odc, (var, s2))

    def place_outer_u_staircase(self, var, side_idx, s_start, seg3_blocks):
        cfg = [
            (self.r_top, self.c_left, self.r_top, self.c_right, -1, 0, 0, 1),
            (self.r_top, self.c_right, self.r_bot, self.c_right, 0, 1, 1, 0),
            (self.r_bot, self.c_right, self.r_bot, self.c_left, 1, 0, 0, -1),
            (self.r_bot, self.c_left, self.r_top, self.c_left, 0, -1, -1, 0),
        ]
        r1, c1, r2, c2, odr, odc, adr, adc = cfg[side_idx]
        self.put(r1 + odr, c1 + odc, (var, s_start))
        self.put(r1 + 3 * odr, c1 + 3 * odc, (var, 1 - s_start))
        self.put(r1 + 4 * odr, c1 + 4 * odc, (var, s_start))
        cur_r, cur_c, cur_s = r1 + 5 * odr, c1 + 5 * odc, s_start
        self.place_turn(cur_r, cur_c, odr, odc, adr, adc)
        er, ec, cur_s = self.place_wire(cur_r + adr, cur_c + adc, adr, adc, 'P', var, 1 - cur_s)
        cur_r, cur_c = er + adr, ec + adc
        self.place_turn(cur_r, cur_c, adr, adc, odr, odc)
        er, ec, cur_s = self.place_wire(cur_r + odr, cur_c + odc, odr, odc, 'S', var, 1 - cur_s)
        cur_r, cur_c = er + odr, ec + odc
        self.place_turn(cur_r, cur_c, odr, odc, adr, adc)
        er, ec, cur_s = self.place_wire(cur_r + adr, cur_c + adc, adr, adc, 'P', var, 1 - cur_s)
        cur_r, cur_c = er + adr, ec + adc
        self.place_turn(cur_r, cur_c, adr, adc, odr, odc)
        er, ec, cur_s = self.place_wire(cur_r + odr, cur_c + odc, odr, odc, 'S', var, 1 - cur_s)
        cur_r, cur_c = er + odr, ec + odc
        self.place_turn(cur_r, cur_c, odr, odc, adr, adc)
        er, ec, cur_s = self.place_wire(cur_r + adr, cur_c + adc, adr, adc, seg3_blocks, var, 1 - cur_s)
        t2r, t2c = er + adr, ec + adc
        assert (t2r, t2c) == (r2 + 9 * odr, c2 + 9 * odc)
        self.place_turn(t2r, t2c, adr, adc, -odr, -odc)
        er, ec, _ = self.place_wire(t2r - odr, t2c - odc, -odr, -odc, 'PPP', var, 1 - cur_s)
        assert (er - odr, ec - odc) == (r2, c2)


def extract_sat(B):
    g, H, W = B.g, B.H, B.W
    gate_coords = [(gr, gc) for gr, gc, _ in B.gates]
    clauses = []
    for gr, gc in gate_coords:
        clauses.append((2, [g[gr + dr][gc + dc] for dr, dc in [(-1, 0), (0, 1), (1, 0), (0, -1)]]))
    tot_const = 0
    tot_coeffs = [0] * 8
    for r in range(H):
        for c in range(W):
            x = g[r][c]
            if x == 'M':
                tot_const += 1
            elif isinstance(x, tuple):
                v, s = x
                if s == 1:
                    tot_coeffs[v] += 1
                else:
                    tot_const += 1
                    tot_coeffs[v] -= 1
    return gate_coords, clauses, tot_const, tot_coeffs


def verify_board(B, sol, target_mines):
    g, H, W = B.g, B.H, B.W
    gate_coords = [(gr, gc) for gr, gc, _ in B.gates]
    gate_set = set(gate_coords)

    # 1. Symbolic zero-leakage check on all non-gate '.' cells
    for r in range(H):
        for c in range(W):
            if g[r][c] == '.' and (r, c) not in gate_set:
                coeffs = {}
                for dr in (-1, 0, 1):
                    for dc in (-1, 0, 1):
                        if dr == 0 and dc == 0:
                            continue
                        nr, nc = r + dr, c + dc
                        if 0 <= nr < H and 0 <= nc < W and isinstance(g[nr][nc], tuple):
                            v, s = g[nr][nc]
                            coeffs[v] = coeffs.get(v, 0) + (1 if s == 1 else -1)
                nz = {v: k for v, k in coeffs.items() if k != 0}
                assert not nz, f"Leak at {(r, c)}: {nz}"

    # 2. Build raw mine grid & raw Minesweeper clue numbers
    mines = [[0] * W for _ in range(H)]
    M_cells = []
    V_cells = []
    for r in range(H):
        for c in range(W):
            x = g[r][c]
            if x == 'M':
                mines[r][c] = 1
                M_cells.append([r, c])
            elif isinstance(x, tuple):
                v, s = x
                mines[r][c] = sol[v] if s == 1 else (1 - sol[v])
                V_cells.append([r, c])

    total_m = sum(sum(row) for row in mines)
    assert total_m == target_mines, f"Mine count mismatch: {total_m} != {target_mines}"

    all_numbers = [
        [
            sum(
                mines[r + dr][c + dc]
                for dr in (-1, 0, 1)
                for dc in (-1, 0, 1)
                if (dr or dc) and 0 <= r + dr < H and 0 <= c + dc < W
            )
            for c in range(W)
        ]
        for r in range(H)
    ]

    # 3. Single-click deterministic local cascade from B.start_cell on a 100% covered board
    def neighbors(r, c):
        return [
            (r + dr, c + dc)
            for dr in (-1, 0, 1)
            for dc in (-1, 0, 1)
            if (dr or dc) and 0 <= r + dr < H and 0 <= c + dc < W
        ]

    opened = set()
    flagged = set()

    def open_cell(rc):
        if rc in opened:
            return
        r0, c0 = rc
        assert mines[r0][c0] == 0, f"Local cascade opened mine at {rc}"
        assert g[r0][c0] == '.', f"Local cascade leaked wire cell at {rc}"
        q = deque([rc])
        opened.add(rc)
        while q:
            r, c = q.popleft()
            if all_numbers[r][c] == 0:
                for nb in neighbors(r, c):
                    if nb not in opened and nb not in flagged:
                        assert g[nb[0]][nb[1]] == '.', f"0-flood leaked {nb}"
                        opened.add(nb)
                        q.append(nb)

    open_cell(B.start_cell)
    first_click_opened = len(opened)

    changed = True
    while changed:
        changed = False
        cons_map = {}
        for r, c in list(opened):
            cov = [nb for nb in neighbors(r, c) if nb not in opened and nb not in flagged]
            fl = sum(1 for nb in neighbors(r, c) if nb in flagged)
            if not cov:
                continue
            rem = all_numbers[r][c] - fl
            if rem == 0:
                for nb in cov:
                    open_cell(nb)
                changed = True
            elif rem == len(cov):
                for nb in cov:
                    assert g[nb[0]][nb[1]] == 'M', f"Local cascade flagged non-wall {nb}"
                    flagged.add(nb)
                changed = True
            else:
                cons_map[frozenset(cov)] = rem
        if changed:
            continue

        sub_changed = True
        while sub_changed and not changed:
            sub_changed = False
            items = list(cons_map.items())
            by_cell = {}
            for idx, (s, _) in enumerate(items):
                for cell in s:
                    by_cell.setdefault(cell, []).append(idx)
            new_cons = {}
            for i, (s1, r1) in enumerate(items):
                cand = set()
                for cell in s1:
                    for j in by_cell[cell]:
                        if j != i:
                            cand.add(j)
                for j in cand:
                    s2, r2 = items[j]
                    only2 = s2 - s1
                    only1 = s1 - s2
                    if r2 - r1 == len(only2) and (only2 or only1):
                        for nb in only2:
                            assert g[nb[0]][nb[1]] == 'M', f"1-2 flagged non-wall {nb}"
                            flagged.add(nb)
                        for nb in only1:
                            open_cell(nb)
                        changed = True
                    elif s1 < s2:
                        diff = only2
                        drem = r2 - r1
                        if diff not in cons_map and diff not in new_cons:
                            new_cons[diff] = drem
            if new_cons and not changed:
                cons_map.update(new_cons)
                sub_changed = True

    expected_safe = {(r, c) for r in range(H) for c in range(W) if g[r][c] == '.'}
    expected_M = {(r, c) for r in range(H) for c in range(W) if g[r][c] == 'M'}
    assert opened == expected_safe, f"Cascade missed {len(expected_safe - opened)} safe cells"
    assert flagged == expected_M, f"Cascade missed {len(expected_M - flagged)} wall mines"
    assert gate_set <= opened, "Not all 5 gates opened"

    # 4. Independent raw-board exact backtracking solver (zero circuit knowledge)
    unknowns = sorted(
        (r, c) for r in range(H) for c in range(W) if (r, c) not in opened and (r, c) not in flagged
    )
    u_idx = {rc: i for i, rc in enumerate(unknowns)}
    N = len(unknowns)
    assert N == len(V_cells)

    raw_cons_set = set()
    for r, c in opened:
        u_nbs = []
        fl = 0
        for nb in neighbors(r, c):
            if nb in flagged:
                fl += 1
            elif nb in u_idx:
                u_nbs.append(u_idx[nb])
        if u_nbs:
            raw_cons_set.add((tuple(sorted(u_nbs)), all_numbers[r][c] - fl))
    raw_cons = list(raw_cons_set)
    cons_by_var = [[] for _ in range(N)]
    for ci, (vs, _) in enumerate(raw_cons):
        for v in vs:
            cons_by_var[v].append(ci)

    assign = [-1] * N
    found_mine_counts = []

    def bt():
        trail = []
        q = deque()
        for ci, (vs, rem) in enumerate(raw_cons):
            ones = sum(1 for v in vs if assign[v] == 1)
            un = [v for v in vs if assign[v] == -1]
            if ones > rem or ones + len(un) < rem:
                return
            if un and (ones == rem or ones + len(un) == rem):
                q.append(ci)
        while q:
            ci = q.popleft()
            vs, rem = raw_cons[ci]
            ones = sum(1 for v in vs if assign[v] == 1)
            un = [v for v in vs if assign[v] == -1]
            if ones > rem or ones + len(un) < rem:
                for v in trail:
                    assign[v] = -1
                return
            if not un:
                continue
            val = 0 if ones == rem else (1 if ones + len(un) == rem else -1)
            if val == -1:
                continue
            for v in un:
                assign[v] = val
                trail.append(v)
                for cj in cons_by_var[v]:
                    q.append(cj)
        best = max((v for v in range(N) if assign[v] == -1), key=lambda v: len(cons_by_var[v]), default=-1)
        if best == -1:
            found_mine_counts.append(len(flagged) + sum(assign))
        else:
            for val in (0, 1):
                assign[best] = val
                bt()
                assign[best] = -1
        for v in trail:
            assign[v] = -1

    bt()
    assert len(found_mine_counts) == 2, f"Expected 2 local solutions, got {len(found_mine_counts)}"
    assert found_mine_counts.count(target_mines) == 1, f"Expected unique global solution for {target_mines}"

    # 5. CNF hardness check (UP = 0, 1-lookahead + UP = 0)
    _, clauses, _, _ = extract_sat(B)
    cnf = []
    for _, lits in clauses:
        for triple in combinations(lits, 3):
            cnf.append([(v, 1 - s) for v, s in triple])
            cnf.append([(v, s) for v, s in triple])

    def up(init_assign):
        a = dict(init_assign)
        loop = True
        while loop:
            loop = False
            for cl in cnf:
                sat = False
                un = []
                for v, want in cl:
                    if v in a:
                        if a[v] == want:
                            sat = True
                            break
                    else:
                        un.append((v, want))
                if sat:
                    continue
                if len(un) == 0:
                    return None
                if len(un) == 1:
                    v, want = un[0]
                    a[v] = want
                    loop = True
        return a

    assert len(up({})) == 0, "CNF UP should force 0 variables"
    for v in range(8):
        assert up({v: 0}) is not None and up({v: 1}) is not None, f"1-lookahead forced var x{v}"

    # Board starts 100% covered!
    initial_revealed = [[False] * W for _ in range(H)]
    return (
        mines,
        all_numbers,
        initial_revealed,
        M_cells,
        V_cells,
        found_mine_counts,
        first_click_opened,
        len(expected_safe),
    )


def main():
    B = SingleClickOpenCube()
    gate_coords, clauses, tot_c, tot_w = extract_sat(B)
    local_sols = [
        a for a in product((0, 1), repeat=8)
        if all(sum(1 for v, s in lits if a[v] == s) == 2 for _, lits in clauses)
    ]
    assert len(local_sols) == 2
    m0 = tot_c + sum(tot_w[i] * local_sols[0][i] for i in range(8))
    m1 = tot_c + sum(tot_w[i] * local_sols[1][i] for i in range(8))
    assert m0 != m1

    # Strict minimality check
    drop_counts = []
    for d in range(5):
        sub = [c for i, c in enumerate(clauses) if i != d]
        cnt = sum(
            1 for a in product((0, 1), repeat=8)
            if (tot_c + sum(tot_w[i] * a[i] for i in range(8)) == m0)
            and all(sum(1 for v, s in lits if a[v] == s) == 2 for _, lits in sub)
        )
        assert cnt >= 2, f"Not strictly minimal when dropping C{d}: {cnt}"
        drop_counts.append(cnt)

    sol = local_sols[0]
    (
        mines,
        all_numbers,
        initial_revealed,
        M_cells,
        V_cells,
        sol_counts,
        first_click_opened,
        non_wire_safe_count,
    ) = verify_board(B, sol, m0)

    wire_meta = {}
    wire_mines = 0
    for r, c in V_cells:
        v, s = B.g[r][c]
        wire_meta[f"{r},{c}"] = {"var": v, "sign": s}
        if mines[r][c] == 1:
            wire_mines += 1

    clause_strs = [
        " + ".join(f"x{v}" if s else f"¬x{v}" for v, s in lits) + " = 2"
        for _, lits in clauses
    ]

    data = {
        "id": "open-cube-37x42-single-click-01",
        "title": "Open Cube 2-in-4 SAT — Single-Click (37×42)",
        "rows": B.H,
        "cols": B.W,
        "startCell": list(B.start_cell),
        "totalMines": m0,
        "altLocalMines": m1,
        "insulationCount": len(M_cells),
        "wireCount": len(V_cells),
        "wireMines": wire_mines,
        "wireSafe": len(V_cells) - wire_mines,
        "nonWireSafeCount": non_wire_safe_count,
        "firstClickOpened": first_click_opened,
        "dropCounts": drop_counts,
        "mines": mines,
        "numbers": all_numbers,
        "initialRevealed": initial_revealed,
        "insulationMines": M_cells,
        "gates": [
            {"name": f"C{i}", "r": gr, "c": gc, "expr": clause_strs[i]}
            for i, (gr, gc) in enumerate(gate_coords)
        ],
        "wireMeta": wire_meta,
        "satSolution": list(sol),
        "globalConstraint": {"const": tot_c, "coeffs": tot_w, "target": m0},
    }

    out_path = Path(__file__).parent / "puzzle.js"
    out_path.write_text(
        "// Auto-generated and verified by generate_puzzle.py\n"
        f"window.EVIL_PUZZLE = {json.dumps(data, indent=2)};\n",
        encoding="utf-8",
    )
    print(
        f"Verified and exported {out_path} ({B.H}x{B.W}, start={B.start_cell}, "
        f"firstClick={first_click_opened}/{non_wire_safe_count}, "
        f"totalMines={m0}, localCounts={sol_counts}, dropCounts={drop_counts})"
    )


if __name__ == "__main__":
    main()
