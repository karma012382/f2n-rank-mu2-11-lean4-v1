"""Exact integer verifier for all computational claims in the manuscript.

Uses only Python standard-library exact integer arithmetic (FloatOps=0).
"""
import argparse
import sys


def gf2_mul(a: int, b: int, mod_poly: int, deg: int) -> int:
    res = 0
    for _ in range(deg):
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << deg):
            a ^= mod_poly
    return res


def gf2_pow(a: int, e: int, mod_poly: int, deg: int) -> int:
    res = 1
    base = a
    while e > 0:
        if e & 1:
            res = gf2_mul(res, base, mod_poly, deg)
        base = gf2_mul(base, base, mod_poly, deg)
        e >>= 1
    return res


def bit_parity(x: int) -> int:
    return x.bit_count() & 1


def check_direct_constants(force_fail: bool) -> int:
    bad = 0
    # Walsh-Hadamard moment margins for lengths 13, 19 and weights 24, 28
    d4 = 19 * 19 + 2 * 19 * 18
    exc = 19 ** 4 - 25 * (19 ** 2)
    g19 = d4 * 512 - 25 * 19 * 512 - 2 * exc
    g13 = (13 - 3) * 32 - (13 ** 2 + 2 * 13 - 3)
    g24 = 24 * (8 ** 2) * 16 - (8 * (2 * (24 ** 2)) + 8 * 7 * (16 ** 2))
    g28 = 28 * 256 - (16 * 256 + 2 * (28 ** 2 - 16))
    if not (d4 == 1045 and exc == 121296 and g19 == 49248):
        bad += 1
    if not (g13 == 128 and g24 == 1024 and g28 == 1536):
        bad += 1
    if not (32 ** 3 - 64 * 32 == 30720 and 30720 % (2 * 2048) == 2048):
        bad += 1
    if (2 ** 5 - 1) % 11 != 9:
        bad += 1

    # Admissible nonzero weights for even [32, 11, >= 12] codes
    admissible = [0] * 33
    for v in range(12, 26):
        if v % 2 == 0 and v not in (14, 18, 22):
            admissible[v] = 1
    for v2 in range(26, 33):
        for h in range(12, v2 - 11):
            if admissible[h] and admissible[v2 - h]:
                admissible[v2] = 1
    for t in range(12, 33):
        if admissible[t] and t % 4 != 0:
            bad += 1
    if sum(admissible[w] for w in (12, 16, 20, 24, 28, 32)) != 6:
        bad += 1

    # F_{2^11} = F_2[x] / (x^11 + x^2 + 1), mask 2053 = (1<<11) | (1<<2) | 1
    poly11 = 2053
    cubes = set()
    fixed = 0
    period11 = 0
    for x in range(1, 2048):
        cubes.add(gf2_pow(x, 3, poly11, 11))
        y = x
        per = 0
        for step in range(1, 12):
            y = gf2_pow(y, 4, poly11, 11)
            if per == 0 and y == x:
                per = step
        if y != x:
            bad += 1
        if per == 1:
            fixed += 1
        elif per == 11:
            period11 += 1
        else:
            bad += 1
    if len(cubes) != 2047 or fixed != 1 or period11 != 2046:
        bad += 1
    if force_fail:
        bad += 1
    print(f"[direct_constants] g13={g13} g19={g19} g24={g24} g28={g28} "
          f"fixed={fixed} period11={period11} bad={bad}")
    return bad


def check_common_coordinate_bounds() -> int:
    bad = 0
    cases = 0
    improved = 0
    records = []
    for q in range(2, 6):
        for n in range(1, 13):
            for t in range(1, n + 1):
                for h in range(0, t):
                    d = t - h
                    m = n
                    for e in range(1, n + 1):
                        if n % e == 0:
                            cand = e * (2 * ((d + e - 1) // e) - 1)
                            if cand < m:
                                m = cand
                    if not (d <= m <= n):
                        bad += 1
                    gs = 1
                    for j in range(d):
                        top = gs * (q ** (t - j) - 1)
                        bot = q ** (j + 1) - 1
                        if top % bot != 0:
                            bad += 1
                        gs = top // bot
                    ball = 1
                    for r in range(1, h + 1):
                        num = 1
                        den = 1
                        for z in range(r):
                            num *= (q ** t - q ** z) ** 2
                            den *= q ** r - q ** z
                        if num % den != 0:
                            bad += 1
                        ball += num // den
                    if gs > ball:
                        bad += 1
                    if h == 0:
                        if not (gs == 1 and ball == 1):
                            bad += 1
                    else:
                        if not (gs < ball):
                            bad += 1
                        improved += 1
                    cases += 1
                    if q == 2 and t == 5 and h == 1 and n >= 9:
                        records.append((n, gs * (q ** (n - m)), ball * (q ** (n - m))))
    expected_records = [(9, 124, 3848), (10, 992, 30784), (11, 496, 15392), (12, 7936, 246272)]
    if cases != 1456 or improved != 1144 or records != expected_records:
        bad += 1
    print(f"[common_coordinate_bounds] cases={cases} improved={improved} "
          f"records={records} bad={bad}")
    return bad


def gf2_rref_solve(rows: list[int], nvars: int):
    """Solve augmented GF(2) linear system (bit nvars is RHS). Return (rank, part, basis)."""
    mat = list(rows)
    piv_cols = []
    r = 0
    for c in range(nvars):
        piv = -1
        for i in range(r, len(mat)):
            if (mat[i] >> c) & 1:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= mat[r]
        piv_cols.append(c)
        r += 1
    for i in range(r, len(mat)):
        if (mat[i] >> nvars) & 1:
            return r, None, []
    part = 0
    for idx, c in enumerate(piv_cols):
        if (mat[idx] >> nvars) & 1:
            part |= 1 << c
    piv_set = set(piv_cols)
    free_cols = [c for c in range(nvars) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = 1 << fc
        for idx, c in enumerate(piv_cols):
            if (mat[idx] >> fc) & 1:
                vec |= 1 << c
        basis.append(vec)
    return r, part, basis


def check_gram_boundary_examples() -> int:
    bad = 0
    # F_2[u] / (u^3 + u^2 + 1), mod_poly = 13, linear functional P(a+bu+cu^2) = a+c (mask 5)
    poly3 = 13
    abc = []
    rows = [0] * 30
    for u in range(64):
        a = 1 + 2 * (u % 4)
        b = 1 + 2 * ((u // 4) % 4)
        c = 1 + 2 * (u // 16)
        if (bit_parity(a & 2) + bit_parity(b & 2) + bit_parity(c & 2)) % 2 == 0:
            n = len(abc)
            abc.append((a, b, c))
            for i in range(3):
                for j in range(3):
                    for k in range(3):
                        if bit_parity(a & (1 << i)) and bit_parity(b & (1 << j)) and bit_parity(c & (1 << k)):
                            rows[9 * i + 3 * j + k] |= 1 << n
            for side, v in enumerate((a, b, c)):
                if bit_parity(v & 2) and bit_parity(v & 4):
                    rows[27 + side] |= 1 << n
    if len(abc) != 32:
        bad += 1
    for i in range(27):
        exp = (i // 9) + ((i // 3) % 3) + (i % 3)
        zz = gf2_pow(2, exp, poly3, 3)
        if bit_parity(zz & 5):
            rows[i] |= 1 << 32
    rank, part, basis = gf2_rref_solve(rows, 32)
    if rank != 23 or part is None or len(basis) != 9:
        bad += 1
        return bad
    bestmask = part
    for h in range(512):
        cur = part
        for b0 in range(9):
            if (h >> b0) & 1:
                cur ^= basis[b0]
        if cur.bit_count() < bestmask.bit_count():
            bestmask = cur
    if bestmask != 315630602 or bestmask.bit_count() != 9:
        bad += 1
    vec = [[0] * 8 for _ in range(3)]
    for num in range(32):
        if (bestmask >> num) & 1:
            for side in range(3):
                for arg in range(8):
                    if bit_parity(abc[num][side] & arg):
                        vec[side][arg] |= 1 << num
    for x in range(8):
        for y in range(8):
            for s in range(3):
                if bit_parity(vec[s][x] & vec[s][y]) != bit_parity(x & 5) * bit_parity(y & 5):
                    bad += 1
            xy = gf2_mul(x, y, poly3, 3)
            for z in range(8):
                xyz = gf2_mul(xy, z, poly3, 3)
                if bit_parity(vec[0][x] & vec[1][y] & vec[2][z]) != bit_parity(xyz & 5):
                    bad += 1
    if not (vec[0][1] == bestmask and vec[1][1] == bestmask and vec[2][1] == bestmask):
        bad += 1
    if (vec[0][2] ^ vec[1][2]) != vec[2][2] or bit_parity(vec[0][2] & vec[1][2]) != 1:
        bad += 1
    weights0 = [v.bit_count() for v in vec[0]]
    if weights0 != [0, 9, 6, 3, 5, 4, 3, 6]:
        bad += 1
    # Adding 4 zero-sum triples (a, 1, 1) raises first self-Gram rank while preserving multiplication
    aplus = [vec[0][y] for y in range(8)]
    for y in range(8):
        for p2 in range(4):
            if bit_parity((1 + 2 * p2) & y):
                aplus[y] |= 1 << (32 + p2)
    if bit_parity(aplus[2] & aplus[4]) == bit_parity(2 & 5) * bit_parity(4 & 5):
        bad += 1
    if aplus[1].bit_count() != 13:
        bad += 1
    print(f"[gram_boundary_examples] rank={rank} bestmask={bestmask} len=9 weights0={weights0} bad={bad}")
    return bad


def check_tower_constructions() -> int:
    bad = 0
    # F_8 = F_2[u]/(u^3 + u + 1), mod_poly = 11
    mul8 = [[gf2_mul(i, j, 11, 3) for j in range(8)] for i in range(8)]

    # Irreducibility of T^3 + T + u over F_8 (u = 2)
    roots = [0] * 8
    for u in range(8):
        v = mul8[u][mul8[u][u]] ^ u
        roots[v] += 1
    if roots[2] != 0:
        bad += 1

    # Irreducibility of T^4 + T + 1 over F_8: no roots and no quadratic factors
    for u in range(8):
        sq = mul8[u][u]
        if (mul8[sq][sq] ^ u ^ 1) == 0:
            bad += 1
    for h in range(8):
        for j2 in range(8):
            rem0 = 1 ^ mul8[j2][mul8[h][h] ^ j2]
            rem1 = 1 ^ mul8[h][mul8[h][h]]
            if rem0 == 0 and rem1 == 0:
                bad += 1

    in8 = [1, 2, 4, 3, 5, 6]
    out8 = [7, 5, 1, 2, 4, 3]
    # Verify 6-term F_8 multiplication directly
    for x in range(8):
        for y in range(8):
            got = 0
            for idx in range(6):
                if bit_parity(in8[idx] & x) and bit_parity(in8[idx] & y):
                    got ^= out8[idx]
            if got != mul8[x][y]:
                bad += 1

    expected_a9 = [1, 2, 4, 3, 5, 6, 73, 146, 292, 219, 365, 438, 161, 426, 340,
                   267, 501, 254, 233, 314, 116, 467, 157, 334, 401, 242, 492, 355, 125, 286]
    expected_c9 = [235, 398, 471, 357, 89, 178, 476, 371, 126, 175, 269, 209, 396, 467, 358,
                   95, 181, 313, 460, 339, 102, 159, 309, 249, 368, 120, 168, 264, 208, 416]
    expected_a12 = [1, 2, 4, 3, 5, 6, 585, 1170, 2340, 1755, 2925, 3510, 2721, 4010, 3412,
                    1291, 2037, 766, 1257, 3386, 2676, 2515, 3741, 1870, 1937, 2290, 1004,
                    3939, 1149, 2846, 3545, 1634, 3788, 3003, 789, 2222, 3889, 858, 1724,
                    3179, 2445, 1510]
    expected_c12 = [2930, 636, 1195, 2318, 1751, 3493, 2698, 788, 1251, 2462, 2039, 3453,
                    2207, 1845, 3321, 4010, 3020, 851, 2348, 1739, 3478, 4071, 2909, 625,
                    699, 1326, 2255, 1941, 3553, 3930, 609, 1178, 2356, 1787, 3502, 4047,
                    150, 295, 221, 433, 506, 364]

    powers = [[1] * 8 for _ in range(7)]
    for t in range(7):
        for p in range(1, 8):
            powers[t][p] = mul8[t][powers[t][p - 1]]

    checks = []
    for d in (3, 4):
        m = 2 * d - 1
        coef = 5 - d
        rankt = 6 * m
        nbits = 3 * d
        leftm = [0] * rankt
        outputm = [0] * rankt
        for point in range(m):
            poly = [0] * 8
            poly[0] = 1
            den = 1
            for other in range(m):
                if other != point:
                    den = mul8[den][point ^ other]
                    for kk in range(m - 1):
                        idx = m - 1 - kk
                        poly[idx] = poly[idx - 1] ^ mul8[poly[idx]][other]
                    poly[0] = mul8[poly[0]][other]
            inv = 0
            for trial in range(1, 8):
                if mul8[den][trial] == 1:
                    inv = trial
            if inv == 0:
                bad += 1
            for a in range(d - 1):
                pivot = m - 1 - a
                poly[pivot - d] ^= mul8[poly[pivot]][coef]
                poly[pivot - d + 1] ^= poly[pivot]
            for b in range(6):
                row = 6 * point + b
                lm = 0
                om = 0
                for z in range(d):
                    om += mul8[out8[b]][mul8[inv][poly[z]]] * (8 ** z)
                    for g in range(3):
                        if bit_parity(in8[b] & mul8[1 << g][powers[point][z]]):
                            lm += 1 << (3 * z + g)
                leftm[row] = lm
                outputm[row] = om
        if len(set(leftm)) != rankt or len(set(outputm)) != rankt:
            bad += 1
        if d == 3 and (leftm != expected_a9 or outputm != expected_c9):
            bad += 1
        if d == 4 and (leftm != expected_a12 or outputm != expected_c12):
            bad += 1
        eq_count = 0
        for x in range(nbits):
            for y in range(nbits):
                scale = mul8[1 << (x % 3)][1 << (y % 3)]
                ex = (x // 3) + (y // 3)
                if ex < d:
                    expect = scale * (8 ** ex)
                else:
                    expect = (mul8[scale][coef] + 8 * scale) * (8 ** (ex - d))
                got = 0
                for b0 in range(rankt):
                    if ((leftm[b0] >> x) & 1) and ((leftm[b0] >> y) & 1):
                        got ^= outputm[b0]
                if got != expect:
                    bad += 1
                eq_count += nbits
        checks.append((nbits, rankt, eq_count))
    if checks != [(9, 30, 729), (12, 42, 1728)]:
        bad += 1
    print(f"[tower_constructions] checks={checks} repeats=0 bad={bad}")
    return bad


def check_interpolation_menu() -> int:
    bad = 0
    cost = [0, 1, 3, 6, 9, 13, 15, 21, 24]
    tally = []
    for typeidx in range(6):
        tracev = typeidx - 3
        seq = [0] * 9
        counts = [0] * 9
        seq[0] = 2
        seq[1] = tracev
        for j in range(1, 9):
            if j >= 2:
                seq[j] = tracev * seq[j - 1] - 2 * seq[j - 2]
            rational = (1 << j) + 1
            if typeidx > 0:
                rational -= seq[j]
            for d in range(1, j):
                if j % d == 0:
                    rational -= d * counts[d]
            if rational < 0 or rational % j != 0:
                bad += 1
            counts[j] = rational // j
        dp = [1000] * 26
        dp[0] = 0
        for degree in range(1, 9):
            for _ in range(counts[degree]):
                for i in range(25, 0, -1):
                    c1 = dp[max(0, i - degree)] + cost[degree]
                    c2 = dp[max(0, i - 2 * degree)] + 3 * cost[degree]
                    c3 = dp[max(0, i - 3 * degree)] + 5 * cost[degree]
                    if c1 < dp[i]:
                        dp[i] = c1
                    if c2 < dp[i]:
                        dp[i] = c2
                    if c3 < dp[i]:
                        dp[i] = c3
        row = []
        for n in range(9, 13):
            need = 2 * n - 1 if typeidx == 0 else 2 * n
            row.append(dp[need])
        tally.append(row)
    expected = [
        [30, 35, 39, 44],
        [32, 37, 41, 46],
        [31, 35, 40, 44],
        [30, 34, 40, 45],
        [31, 35, 39, 43],
        [33, 38, 42, 47],
    ]
    if tally != expected:
        bad += 1
    print(f"[interpolation_menu] rows={len(tally)} min_by_deg={[min(r[i] for r in tally) for i in range(4)]} bad={bad}")
    return bad


def check_bch_sharpness() -> int:
    """Construct the primitive binary BCH [31, 11, 11] code and verify N_2(11, 11) = 31."""
    bad = 0
    # F_32 = F_2[a] / (a^5 + a^2 + 1), mod_poly = 37
    # Cyclotomic cosets of 1, 3, 5, 7 mod 31 have total degree 20 -> [31, 11, 11] BCH code.
    # Multiply (x - a^r) over F_32 for r in union of cosets of 1, 3, 5, 7.
    roots = set()
    for r0 in (1, 3, 5, 7):
        r = r0
        for _ in range(5):
            roots.add(r % 31)
            r = (2 * r) % 31
    if len(roots) != 20:
        bad += 1
    # Polynomial over F_32 represented as list of F_32 elements
    poly = [1]
    for r in sorted(roots):
        ar = gf2_pow(2, r, 37, 5)
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] ^= gf2_mul(c, ar, 37, 5)
            nxt[i + 1] ^= c
        poly = nxt
    gen_mask = 0
    for i, c in enumerate(poly):
        if c not in (0, 1):
            bad += 1
        if c == 1:
            gen_mask |= 1 << i
    if gen_mask != 1451733:
        bad += 1
    # Generate all 2048 codewords of [31, 11, 11] and its parity extension [32, 11, 12]
    rows31 = [gen_mask << k for k in range(11)]
    hist31 = {}
    hist32 = {}
    for mask in range(2048):
        cw = 0
        for k in range(11):
            if (mask >> k) & 1:
                cw ^= rows31[k]
        w31 = cw.bit_count()
        hist31[w31] = hist31.get(w31, 0) + 1
        w32 = w31 + (w31 & 1)
        hist32[w32] = hist32.get(w32, 0) + 1
    if hist32 != {0: 1, 12: 496, 16: 1054, 20: 496, 32: 1}:
        bad += 1
    if min(w for w in hist31 if w > 0) != 11:
        bad += 1
    print(f"[bch_sharpness] gen={gen_mask} d31=11 ext_enum={hist32} bad={bad}")
    return bad


def main():
    parser = argparse.ArgumentParser(description="Exact integer certificate verifier.")
    parser.add_argument("--force-fail", action="store_true",
                        help="inject a deliberate failure to test negative exit")
    args = parser.parse_args()

    bad = 0
    bad += check_direct_constants(args.force_fail)
    bad += check_common_coordinate_bounds()
    bad += check_gram_boundary_examples()
    bad += check_tower_constructions()
    bad += check_interpolation_menu()
    bad += check_bch_sharpness()

    if bad == 0:
        print("FloatOps=0 BAD=0 EXIT=0")
        sys.exit(0)
    print(f"FloatOps=0 BAD={bad} EXIT=1")
    sys.exit(1)


if __name__ == "__main__":
    main()
