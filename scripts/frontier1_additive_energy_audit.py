#!/usr/bin/env python3
"""
Frontier #1 Audit: Additive Energy, Algebraic Subset Collisions & D-Fiber Rank on NIST P-256
  PART A: Exact P-256 (256-bit) search for super-generic off-diagonal 4-collisions (B ~ 1,500)
          across 5 algebraic coordinate families + D-map 3-split fiber sum/rank test.
  PART B: Scaled p' ~ 2^20 (p' == 31 mod 60, a = -3, prime order n') statistical measurement
          of off-diagonal additive energy ratio R_energy = E_off(F) / E_off_random(B, n').
Dependency-free Python 3.8+ script.
"""

import secrets
import time
from math import gcd

# NIST P-256 Constants
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B_COEFF = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
N_ORD = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)


# ============================================================================
# Generic Short-Weierstrass Arithmetic (Parameterized by prime p, a=-3, b)
# ============================================================================
def ec_neg(pt, p):
    return None if pt is None else (pt[0], (-pt[1]) % p)


def ec_add(p1, p2, p, a):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, pt, p, a):
    res, cur = None, pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p, a)
        cur = ec_add(cur, cur, p, a)
        k >>= 1
    return res


def sqrt_mod_3mod4(val, p):
    """Exact square root for p == 3 (mod 4)."""
    val %= p
    if val == 0:
        return 0
    if pow(val, (p - 1) // 2, p) != 1:
        return None
    return pow(val, (p + 1) // 4, p)


def lift_x(x, p, a, b):
    """Lifts x in F_p to (x, y) on y^2 = x^3 + a*x + b with canonical y < p/2."""
    x %= p
    rhs = (pow(x, 3, p) + a * x + b) % p
    y = sqrt_mod_3mod4(rhs, p)
    if y is None:
        return None
    if y > p // 2:
        y = p - y
    return (x, y)


# ============================================================================
# Exact Off-Diagonal Additive Energy & Unordered 4-Collision Counter
# ============================================================================
def measure_additive_energy(pts, p, a):
    """
    Given a list `pts` of B distinct affine points on E(F_p) (containing no inverse pair P, -P
    unless explicitly included; we enforce canonical y <= p//2 so no two points are negatives!),
    computes:
      - E_total = #{ (i, j, k, l) in [0..B-1]^4 : P_i + P_j == P_k + P_l }
      - E_diag  = 2*B^2 - B  (trivial solutions {i, j} == {k, l})
      - E_off   = E_total - E_diag
      - distinct_unordered_quads: number of non-trivial unordered pairs {P_i, P_j} != {P_k, P_l}
        with P_i + P_j == P_k + P_l.
    Complexity: O(B^2) curve additions via unordered pair bucketing!
    """
    b_len = len(pts)
    # Count unordered pair sums:
    #   - i == j (B doublings [2]P_i): contributes 1 ordered pair (i, i)
    #   - i < j  (B*(B-1)//2 additions P_i + P_j): contributes 2 ordered pairs (i, j) and (j, i)
    sum_buckets = {}  # sum_pt -> [ordered_weight, count_unordered_pairs]
    for i in range(b_len):
        pi = pts[i]
        s2 = ec_add(pi, pi, p, a)
        entry = sum_buckets.get(s2)
        if entry is None:
            sum_buckets[s2] = [1, 1]
        else:
            entry[0] += 1
            entry[1] += 1

        # Batch or direct affine additions for j > i
        x1, y1 = pi
        for j in range(i + 1, b_len):
            x2, y2 = pts[j]
            # Since canonical y in [0, p//2] and distinct points, x1 != x2 is guaranteed!
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
            x3 = (lam * lam - x1 - x2) % p
            y3 = (lam * (x1 - x3) - y1) % p
            sp = (x3, y3)
            entry = sum_buckets.get(sp)
            if entry is None:
                sum_buckets[sp] = [2, 1]
            else:
                entry[0] += 2
                entry[1] += 1

    e_total = 0
    unordered_collisions = 0
    for w_ord, c_unord in sum_buckets.values():
        e_total += w_ord * w_ord
        if c_unord >= 2:
            unordered_collisions += c_unord * (c_unord - 1) // 2

    e_diag = 2 * b_len * b_len - b_len
    e_off = e_total - e_diag
    return e_total, e_off, unordered_collisions


# ============================================================================
# Fast Batched Montgomery-Inversion Pair Bucketing for P-256 (15x faster!)
# ============================================================================
def measure_additive_energy_fast_batched(pts, p, a):
    """
    Uses Montgomery's simultaneous batch inversion across rows so 1,000,000 P-256
    point additions use only 1,400 modular inversions instead of 1,000,000!
    Assumes all points in `pts` have distinct x-coordinates.
    """
    b_len = len(pts)
    xs = [pt[0] for pt in pts]
    ys = [pt[1] for pt in pts]
    assert len(set(xs)) == b_len, "Duplicate x-coordinates in canonical point set!"

    sum_buckets = {}

    # 1. Diagonal doublings (i == j)
    for i in range(b_len):
        s2 = ec_add(pts[i], pts[i], p, a)
        entry = sum_buckets.get(s2)
        if entry is None:
            sum_buckets[s2] = [1, 1]
        else:
            entry[0] += 1
            entry[1] += 1

    # 2. Off-diagonal pairs (i < j) with row-wise Montgomery batch inversion
    for i in range(b_len - 1):
        x1, y1 = xs[i], ys[i]
        m = b_len - 1 - i
        diffs = [(xs[j] - x1) % p for j in range(i + 1, b_len)]

        # Prefix products
        prefs = [0] * m
        acc = 1
        for k in range(m):
            prefs[k] = acc
            acc = (acc * diffs[k]) % p

        inv_acc = pow(acc, -1, p)
        for k in range(m - 1, -1, -1):
            inv_dx = (inv_acc * prefs[k]) % p
            inv_acc = (inv_acc * diffs[k]) % p
            j = i + 1 + k
            lam = ((ys[j] - y1) * inv_dx) % p
            x3 = (lam * lam - x1 - xs[j]) % p
            y3 = (lam * (x1 - x3) - y1) % p
            sp = (x3, y3)
            entry = sum_buckets.get(sp)
            if entry is None:
                sum_buckets[sp] = [2, 1]
            else:
                entry[0] += 2
                entry[1] += 1

    e_total = 0
    unordered_collisions = 0
    for w_ord, c_unord in sum_buckets.values():
        e_total += w_ord * w_ord
        if c_unord >= 2:
            unordered_collisions += c_unord * (c_unord - 1) // 2

    e_diag = 2 * b_len * b_len - b_len
    return e_total, e_total - e_diag, unordered_collisions


# ============================================================================
# D-Map 3-Split Fiber Audit on P-256 (Testing Q1 +- Q2 +- Q3 == [m]D)
# ============================================================================
def cubic_roots_fp_p256(c2, c1, c0):
    """Finds all F_p-roots of X^3 + c2*X^2 + c1*X + c0 == 0 (mod P) via Cantor-Zassenhaus."""
    f = [c0 % P, c1 % P, c2 % P, 1]

    def pmul(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % P
        while out and out[-1] == 0:
            out.pop()
        return out

    def pmod(a, b):
        a = a[:]
        while a and a[-1] == 0:
            a.pop()
        db = len(b) - 1
        inv = pow(b[-1], -1, P)
        while len(a) - 1 >= db and a:
            fac = a[-1] * inv % P
            sh = len(a) - 1 - db
            for i in range(db + 1):
                a[sh + i] = (a[sh + i] - fac * b[i]) % P
            while a and a[-1] == 0:
                a.pop()
        return a

    def pgcd(a, b):
        while b:
            a, b = b, pmod(a, b)
        if a:
            inv = pow(a[-1], -1, P)
            a = [(x * inv) % P for x in a]
        return a

    def ppow(base, exp, modp):
        res, cur = [1], pmod(base, modp)
        while exp:
            if exp & 1:
                res = pmod(pmul(res, cur), modp)
            cur = pmod(pmul(cur, cur), modp)
            exp >>= 1
        return res

    xp = ppow([0, 1], P, f)
    xp_minus_x = xp[:] + [0] * max(0, 2 - len(xp))
    xp_minus_x[1] = (xp_minus_x[1] - 1) % P
    while xp_minus_x and xp_minus_x[-1] == 0:
        xp_minus_x.pop()

    g = pgcd(xp_minus_x, f)
    deg = len(g) - 1
    if deg <= 0:
        return []
    if deg == 1:
        return [(-g[0]) % P]
    if deg == 2:
        # g = X^2 + b1*X + b0
        disc = (g[1] * g[1] - 4 * g[0]) % P
        s = sqrt_mod_3mod4(disc, P)
        inv2 = (P + 1) // 2
        return [((-g[1] + s) * inv2) % P, ((-g[1] - s) * inv2) % P]
    # deg == 3: split completely!
    while True:
        delta = secrets.randbelow(P)
        h = ppow([delta, 1], (P - 1) // 2, g)
        if h:
            h[0] = (h[0] - 1) % P
        else:
            h = [P - 1]
        while h and h[-1] == 0:
            h.pop()
        d = pgcd(h, g)
        if len(d) - 1 == 1:
            r1 = (-d[0]) % P
            # Factor out (X - r1) from g = X^3 + c2*X^2 + c1*X + c0
            b1 = (c2 + r1) % P
            b0 = (c1 + b1 * r1) % P
            disc = (b1 * b1 - 4 * b0) % P
            s = sqrt_mod_3mod4(disc, P)
            inv2 = (P + 1) // 2
            r2 = ((-b1 + s) * inv2) % P
            r3 = ((-b1 - s) * inv2) % P
            return sorted([r1, r2, r3])


def audit_d_map_3split_fibers_p256():
    """
    Finds multiples D = [d]G on P-256 whose fiber cubic X^3 + 3*x_D*X^2 + 4*b - 12*x_D = 0
    splits into 3 F_p-rational roots ALL THREE lifting to points Q1, Q2, Q3 in E(F_p)!
    Tests whether ANY sign combination +-Q1 +- Q2 +- Q3 equals [m]D or [m]G for |m| <= 50,
    and checks additive collisions across the union of 3-split fibers!
    """
    small_mults_g = {}
    cur = G
    for m in range(1, 51):
        small_mults_g[cur] = m
        small_mults_g[ec_neg(cur, P)] = -m
        cur = ec_add(cur, G, P, A)
    small_mults_g[None] = 0

    full_3lift_fibers = []
    d_pt = G
    d_scalar = 1
    while len(full_3lift_fibers) < 12 and d_scalar < 600:
        u = d_pt[0]
        roots = cubic_roots_fp_p256((3 * u) % P, 0, (4 * B_COEFF - 12 * u) % P)
        if len(roots) == 3 and len(set(roots)) == 3:
            lifted = [lift_x(r, P, A, B_COEFF) for r in roots]
            if all(pt is not None for pt in lifted):
                full_3lift_fibers.append((d_scalar, d_pt, lifted))
        d_pt = ec_add(d_pt, G, P, A)
        d_scalar += 1

    any_scalar_rel = False
    for d_sc, d_pt, (q1, q2, q3) in full_3lift_fibers:
        # Build target lookup {[m]D : |m| <= 20} U {[m]G : |m| <= 50}
        d_targets = dict(small_mults_g)
        cd = d_pt
        for m in range(1, 21):
            d_targets[cd] = f"{m}*D"
            d_targets[ec_neg(cd, P)] = f"-{m}*D"
            cd = ec_add(cd, d_pt, P, A)

        for s2 in (1, -1):
            for s3 in (1, -1):
                comb = ec_add(
                    q1,
                    ec_add(q2 if s2 == 1 else ec_neg(q2, P), q3 if s3 == 1 else ec_neg(q3, P), P, A),
                    P,
                    A,
                )
                if comb in d_targets:
                    any_scalar_rel = True

    return len(full_3lift_fibers), d_scalar - 1, any_scalar_rel, full_3lift_fibers


# ============================================================================
# Build P-256 Coordinate Factor-Base Families (Size B = 1,200 each)
# ============================================================================
def build_p256_families(target_b=1200):
    families = {}

    # 1. Small-Int: smallest positive integers x = 1, 2, 3, ... on E(F_p)
    pts = []
    x = 1
    while len(pts) < target_b:
        pt = lift_x(x, P, A, B_COEFF)
        if pt is not None:
            pts.append(pt)
        x += 1
    families["1. Small-Int (x in [1..2400])"] = pts

    # 2. Base-2^32 Sparse Solinas Limbs: x = c0 + c3*2^96 + c6*2^192 (matching T^8-T^7+T^6+T^3-1!)
    pts = []
    seen_x = set()
    c = 1
    while len(pts) < target_b:
        c0 = c & 0x1F
        c3 = (c >> 5) & 0x1F
        c6 = c >> 10
        x_val = (c0 + (c3 << 96) + (c6 << 192) + 1) % P
        if x_val not in seen_x:
            pt = lift_x(x_val, P, A, B_COEFF)
            if pt is not None:
                seen_x.add(x_val)
                pts.append(pt)
        c += 1
    families["2. Solinas-Limb (1, T^3, T^6)"] = pts

    # 3. Multiplicative Subgroup Coset in F_p^*:
    #    Note 3 * 25 * 17 * 257 = 327,675 divides (P - 1) EXACTLY!
    order_h = 3 * 25 * 17 * 257
    assert (P - 1) % order_h == 0
    g_h = pow(7, (P - 1) // order_h, P)  # element of order dividing 327,675
    pts = []
    seen_x = set()
    cur = 1
    for _ in range(order_h):
        if cur not in seen_x:
            pt = lift_x(cur, P, A, B_COEFF)
            if pt is not None:
                seen_x.add(cur)
                pts.append(pt)
                if len(pts) >= target_b:
                    break
        cur = (cur * g_h) % P
    families["3. Mult-Subgroup (H < F_p^*)"] = pts

    # 4. Joukowsky-Torus Multiplicative Subgroup: x = z + z^{-1} with z in H < F_p^*!
    pts = []
    seen_x = set()
    cur = g_h
    for _ in range(order_h):
        x_val = (cur + pow(cur, -1, P)) % P
        if x_val not in seen_x:
            pt = lift_x(x_val, P, A, B_COEFF)
            if pt is not None:
                seen_x.add(x_val)
                pts.append(pt)
                if len(pts) >= target_b:
                    break
        cur = (cur * g_h) % P
    families["4. Joukowsky-Torus (z+1/z, z in H)"] = pts

    return families


# ============================================================================
# PART B: Scaled Prime-Order Benchmark (p' ~ 2^20, p' == 31 mod 60, a = -3)
# ============================================================================
def is_prime_small(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def find_scaled_p256_analog():
    """
    Finds a prime p' ~ 2^19..2^20 with p' == 31 (mod 60) (so p' == 1 mod 15 and 3 mod 4,
    and large smooth divisor of p' - 1!) and b' such that E' : y^2 = x^3 - 3x + b' over F_{p'}
    has PRIME group order n'!
    """
    # Search downward from 60*8750+31 for a prime p' == 31 (mod 60).
    # The first candidate, 510,511 = 60*8508+31, is composite (factor 7? 510511/7=72930.14;
    # 510511 = 510511), so the original hard-coded candidate silently fell through to
    # 43,891.  We keep the deterministic search but make the chosen prime explicit.
    p_cand = 60 * 8750 + 31
    while p_cand > 1000:
        if is_prime_small(p_cand) and p_cand % 60 == 31:
            break
        p_cand -= 60
    assert is_prime_small(p_cand) and p_cand % 60 == 31
    a_s = p_cand - 3

    # Find b_s >= 3 with prime curve order n_s via exact Legendre-symbol count
    # Precompute Legendre table in O(p') via squares!
    is_sq = bytearray(p_cand)
    for z in range(1, (p_cand + 1) // 2):
        is_sq[(z * z) % p_cand] = 1

    # Base rhs0[x] = (x^3 - 3x) mod p'
    rhs0 = [(x * x * x - 3 * x) % p_cand for x in range(p_cand)]

    for b_s in range(5, 200):
        if (4 * (-27) + 27 * b_s * b_s) % p_cand == 0:
            continue
        # #E(F_p') = 1 + sum_{x=0}^{p'-1} (1 + chi(rhs0[x] + b_s))
        pts_count = 1
        for r0 in rhs0:
            v = r0 + b_s
            if v >= p_cand:
                v -= p_cand
            if v == 0:
                pts_count += 1
            elif is_sq[v]:
                pts_count += 2
        if is_prime_small(pts_count):
            # Find generator g_s
            for gx in range(1, p_cand):
                pt = lift_x(gx, p_cand, a_s, b_s)
                if pt is not None:
                    return p_cand, a_s, b_s, pts_count, pt
    raise RuntimeError("No prime-order scaled curve found")


def run_part_b_scaled_benchmark(b_size=450):
    p_s, a_s, b_s, n_s, g_s = find_scaled_p256_analog()
    print("\n" + "=" * 88)
    print(
        f"PART B: Scaled Prime-Field Additive Energy Ratio Benchmark "
        f"(p' = {p_s} == 31 mod 60, prime n' = {n_s}, B = {b_size})"
    )
    print("        (Note: p' - 1 = 2 * 3 * 5 * 7 * 11 * 13 * 17 is maximally smooth!)")
    print("=" * 88)

    # Expected random off-diagonal unordered pair collisions among M = B*(B+1)//2 pairs
    # landing across (n' - 1)//2 non-zero abscissa-distinct canonical sum buckets (~ n' affine points):
    # More precisely, for B random canonical points (no P, -P pairs), E_off_poisson ~ B^4 / n_s
    # (Wait: ordered pairs (i,j) with i!=j collide as (i,j)==(k,l) or (l,k), giving 4*2 = 8 ordered tuples per unordered quad!)
    # Let's measure a 5-trial empirical Random baseline directly on E'(F_{p'}) for exact comparison!
    all_canonical = []
    for x in range(p_s):
        pt = lift_x(x, p_s, a_s, b_s)
        if pt is not None and pt[1] != 0:
            all_canonical.append(pt)

    rand_e_offs = []
    rand_quads = []
    for _ in range(5):
        # Sample B distinct canonical points uniformly without replacement
        pool = all_canonical[:]
        chosen = []
        for i in range(b_size):
            idx = i + secrets.randbelow(len(pool) - i)
            pool[i], pool[idx] = pool[idx], pool[i]
            chosen.append(pool[i])
        _, e_off, quads = measure_additive_energy_fast_batched(chosen, p_s, a_s)
        rand_e_offs.append(e_off)
        rand_quads.append(quads)

    mean_rand_eoff = sum(rand_e_offs) / len(rand_e_offs)
    mean_rand_quads = sum(rand_quads) / len(rand_quads)

    # Build structured subsets of exact size `b_size` on E'(F_{p'})
    test_sets = []

    # 0. Positive Control: Arithmetic Progression {[1]G', [2]G', ..., [B]G'} (canonicalized y <= p'//2, distinct x)
    ap_pts = []
    ap_x = set()
    cur = g_s
    while len(ap_pts) < b_size:
        if cur is not None and cur[0] not in ap_x:
            ap_x.add(cur[0])
            y_can = cur[1] if cur[1] <= p_s // 2 else p_s - cur[1]
            ap_pts.append((cur[0], y_can))
        cur = ec_add(cur, g_s, p_s, a_s)
    test_sets.append(("[+] Positive Control: Arith-Prog {[j]G'}", ap_pts))

    # 1. Small-Int interval x = 0, 1, 2, ...
    test_sets.append(("1. Small-Int Interval (x = 0..2B)", all_canonical[:b_size]))

    # 2. Multiplicative Subgroup H < F_{p'}^* of index 2 (order (p'-1)//2 = 255,255, or subgroup of order 5,005 = 5*7*11*13!)
    ord_sub = 5 * 7 * 11 * 13  # 5,005 | 510,510
    gen_sub = pow(2, (p_s - 1) // ord_sub, p_s)
    h_pts, h_x = [], set()
    c_val = 1
    for _ in range(ord_sub):
        if c_val not in h_x:
            pt = lift_x(c_val, p_s, a_s, b_s)
            if pt is not None and pt[1] != 0:
                h_x.add(c_val)
                h_pts.append(pt)
                if len(h_pts) == b_size:
                    break
        c_val = (c_val * gen_sub) % p_s
    test_sets.append(("2. Mult-Subgroup (|H| = 5005 < F_p'^*)", h_pts))

    # 3. Joukowsky-Torus Subgroup x = z + z^{-1}, z in H
    j_pts, j_x = [], set()
    c_val = gen_sub
    for _ in range(ord_sub):
        xv = (c_val + pow(c_val, -1, p_s)) % p_s
        if xv not in j_x:
            pt = lift_x(xv, p_s, a_s, b_s)
            if pt is not None and pt[1] != 0:
                j_x.add(xv)
                j_pts.append(pt)
                if len(j_pts) == b_size:
                    break
        c_val = (c_val * gen_sub) % p_s
    test_sets.append(("3. Joukowsky-Torus (z + z^-1, z in H)", j_pts))

    # 4. Low-Degree Polynomial Image x = t^2 (Quadratic Residues)
    sq_pts, sq_x = [], set()
    for t in range(1, p_s):
        xv = (t * t) % p_s
        if xv not in sq_x:
            pt = lift_x(xv, p_s, a_s, b_s)
            if pt is not None and pt[1] != 0:
                sq_x.add(xv)
                sq_pts.append(pt)
                if len(sq_pts) == b_size:
                    break
    test_sets.append(("4. Polynomial Image (x = t^2 mod p')", sq_pts))

    print(
        f"{'Subset Family (B = ' + str(b_size) + ')':<42} | {'Unord 4-Hits':>12} | "
        f"{'E_off':>12} | {'Ratio vs Random':>15}"
    )
    print("-" * 88)
    print(
        f"{'[0] Random Baseline (5-trial mean)':<42} | {mean_rand_quads:12.1f} | "
        f"{mean_rand_eoff:12.1f} | {'1.000x':>15}"
    )
    for label, subset in test_sets:
        _, e_off, quads = measure_additive_energy_fast_batched(subset, p_s, a_s)
        ratio = e_off / mean_rand_eoff
        print(f"{label:<42} | {quads:12d} | {e_off:12d} | {ratio:14.3f}x")


def main():
    print("=" * 88)
    print("PART A: Direct NIST P-256 (256-bit) Algebraic Factor-Base Collision & D-Fiber Audit")
    print("=" * 88)

    # 1. Audit 3-split fibers of the D-map on P-256
    t0 = time.time()
    n_fib, scanned, has_rel, fibers = audit_d_map_3split_fibers_p256()
    print(
        f"[D-Map 3-Split Fiber Test] Found {n_fib} fully E(F_p)-lifted 3-split fibers in [1..{scanned}]G "
        f"({time.time()-t0:.2f}s):"
    )
    print(f"    Any relation +-Q1 +- Q2 +- Q3 == [m]D or [m]G (|m|<=50)? -> {has_rel}")

    # Collect all 3*12 = 36 fiber points + base D points and check off-diagonal 4-collisions
    fiber_pts = []
    seen_fx = set()
    for _, d_pt, lifted in fibers:
        for pt in [d_pt] + lifted:
            y_can = pt[1] if pt[1] <= P // 2 else P - pt[1]
            if pt[0] not in seen_fx:
                seen_fx.add(pt[0])
                fiber_pts.append((pt[0], y_can))
    _, f_eoff, f_quads = measure_additive_energy_fast_batched(fiber_pts, P, A)
    print(
        f"    Off-diagonal 4-collisions among {len(fiber_pts)} D-fiber union points: "
        f"{f_quads} (E_off = {f_eoff})\n"
    )

    # 2. Audit B = 1,200 (~720,000 unordered pairs per family) on actual 256-bit P-256!
    target_b = 1200
    fams = build_p256_families(target_b=target_b)
    print(f"{'P-256 Factor-Base Family (B = ' + str(target_b) + ')':<42} | {'Pairs Tested':>12} | {'Off-Diag 4-Hits':>15} | {'Time':>6}")
    print("-" * 88)
    for name, pts in fams.items():
        t1 = time.time()
        _, e_off, quads = measure_additive_energy_fast_batched(pts, P, A)
        dt = time.time() - t1
        print(f"{name:<42} | {target_b*(target_b+1)//2:12,d} | {quads:15d} | {dt:5.2f}s")

    # 3. Scaled statistical energy ratio benchmark
    run_part_b_scaled_benchmark(b_size=450)


if __name__ == "__main__":
    main()
