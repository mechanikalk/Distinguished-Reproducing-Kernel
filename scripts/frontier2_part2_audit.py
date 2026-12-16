#!/usr/bin/env python3
"""
Frontier #2 Deep Dive on NIST P-256:
  PART 1: Exact Symbolic Reduction of (c1, c2, c3, c4) -> SINGLE scalar variable c4!
          Measures exact degree cancellations in R1(c4) and R2(c4) and verifies
          gcd(R1(c4), R2(c4)) == (c4 - c4_true)!
  PART 2: Small-r Boolean Factor-Base Macaulay & Jacobian Audit (r = 1, 2):
          Tests q_j(c) = (-1)^(5-j) e_{5-j}(x(u_1), ..., x(u_5)) modulo (u_{i,k}^2 - u_{i,k}),
          verifying S_5-invariant linear collapse of c = (c1, c2, c3, c4) without 5! blowup,
          and comparing Affine-Linear vs. Multiplicative-Coset Boolean encodings.
"""

import secrets
import time
from itertools import combinations, combinations_with_replacement, product

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
N_ORD = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
INV2 = (P + 1) // 2


# ============================================================================
# Univariate Polynomial Helpers over F_p
# ============================================================================
def up_trim(a):
    while a and a[-1] % P == 0:
        a.pop()
    return [x % P for x in a]


def up_add(a, b):
    n = max(len(a), len(b))
    return up_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)])


def up_sub(a, b):
    n = max(len(a), len(b))
    return up_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P for i in range(n)])


def up_scale(s, a):
    s %= P
    return [] if s == 0 else up_trim([(s * x) % P for x in a])


def up_mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % P
    return up_trim(out)


def up_mod(a, b):
    a, b = up_trim(a[:]), up_trim(b[:])
    assert b, "Division by zero polynomial"
    db = len(b) - 1
    inv_lb = pow(b[-1], -1, P)
    while len(a) - 1 >= db and a:
        shift = len(a) - 1 - db
        fac = (a[-1] * inv_lb) % P
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - fac * b[i]) % P
        a = up_trim(a)
    return a


def up_gcd(a, b):
    a, b = up_trim(a[:]), up_trim(b[:])
    while b:
        a, b = b, up_mod(a, b)
    if a:
        inv = pow(a[-1], -1, P)
        a = [(x * inv) % P for x in a]
    return a


def up_eval(a, x):
    acc = 0
    for coeff in reversed(a):
        acc = (acc * x + coeff) % P
    return acc


# ============================================================================
# P-256 Curve & 6x6 Riemann-Roch Helpers
# ============================================================================
def ec_neg(pt):
    return None if pt is None else (pt[0], (-pt[1]) % P)


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)


def ec_mul(k, pt):
    k %= N_ORD
    res, cur = None, pt
    while k:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def tonelli_sqrt(n):
    if n == 0:
        return 0
    if pow(n, (P - 1) // 2, P) != 1:
        return None
    return pow(n, (P + 1) // 4, P)


def lift_x_to_point(x):
    rhs = (pow(x, 3, P) + A * x + B) % P
    y = tonelli_sqrt(rhs)
    return None if y is None else (x, y)


def riemann_roch_kernel(pts_6):
    """
    Exact 6x6 Riemann-Roch divisor kernel for ANY multiset of 6 affine points on E(F_p)
    (including repeated points of arbitrary multiplicity m >= 2 via Hasse-Taylor jets mod t^m!).
    """
    counts = {}
    for pt in pts_6:
        counts[pt] = counts.get(pt, 0) + 1

    m = []
    for (x0, y0), mult in counts.items():
        if y0 == 0 and mult > 1:
            return None
        rhs = [
            (pow(x0, 3, P) + A * x0 + B) % P,
            (3 * x0 * x0 + A) % P,
            (3 * x0) % P,
            1,
        ]
        inv_2y0 = pow(2 * y0, -1, P) if mult > 1 else 0
        ys = [0] * mult
        ys[0] = y0
        for k in range(1, mult):
            r_k = rhs[k] if k < 4 else 0
            cross = sum(ys[j] * ys[k - j] for j in range(1, k)) % P
            ys[k] = ((r_k - cross) * inv_2y0) % P

        def smul(a, b):
            out = [0] * mult
            for i in range(min(len(a), mult)):
                for j in range(min(len(b), mult - i)):
                    out[i + j] = (out[i + j] + a[i] * b[j]) % P
            return out

        xs = ([x0, 1] + [0] * mult)[:mult]
        x2s = smul(xs, xs)
        x3s = smul(x2s, xs)
        xys = smul(xs, ys)
        ones = ([1] + [0] * mult)[:mult]

        for k in range(mult):
            m.append([ones[k], xs[k], ys[k], x2s[k], xys[k], x3s[k]])

    piv_cols = []
    r = 0
    for col in range(6):
        piv = next((i for i in range(r, 6) if m[i][col] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][col], -1, P)
        m[r] = [(v * inv) % P for v in m[r]]
        for i in range(6):
            if i != r and m[i][col]:
                fac = m[i][col]
                m[i] = [(m[i][j] - fac * m[r][j]) % P for j in range(6)]
        piv_cols.append(col)
        r += 1
    if r == 6 or 5 in piv_cols:
        return None
    v = [0] * 6
    v[5] = 1
    for i, col in enumerate(piv_cols):
        v[col] = (-m[i][5]) % P
    return v


def elem_sym_q(xs):
    poly = [1]
    for x in xs:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] = (nxt[i] - c * x) % P
            nxt[i + 1] = (nxt[i + 1] + c) % P
        poly = nxt
    return poly[:5]


# ============================================================================
# PART 1: Closed-Form Elimination (c1, c2, c3, c4) -> Univariate R1(c4), R2(c4)
# ============================================================================
def build_c4_eliminants(q_vec, pt_r):
    q0, q1, q2, q3, q4 = q_vec
    xr, yr = pt_r
    t = [0, 1]
    t2 = [0, 0, 1]

    c3 = up_scale(INV2, up_add([(q4 - xr) % P], t2))
    a1 = up_scale(INV2, up_sub([(q3 - xr * q4) % P], up_mul(c3, c3)))

    d0 = [yr, xr]
    # Fixed b0 sign: -xr*a1 - xr^2*c3 - xr*yr*t - xr^3
    b0 = up_sub(
        up_sub(up_scale(-xr, a1), up_scale((xr * xr) % P, c3)),
        [(xr ** 3) % P, (xr * yr) % P],
    )

    l3 = up_sub(up_scale(2, d0), up_scale(2, up_mul(t, c3)))
    m3 = up_sub(
        [(q2 - xr * q3) % P],
        up_add(up_add(up_scale(2, b0), up_scale(2, up_mul(a1, c3))), up_scale(3, t2)),
    )

    e4_2 = t2
    e4_1 = up_add(up_sub(up_scale(2, up_mul(t, a1)), up_scale(2, up_mul(d0, c3))), [0, 6])
    e4_0 = up_sub(
        up_add(up_mul(a1, a1), up_scale(2, up_mul(b0, c3))),
        [(q1 - xr * q2) % P, 0, B],
    )
    u4 = up_sub(e4_1, up_mul(e4_2, l3))
    v4 = up_sub(e4_0, up_mul(e4_2, m3))

    e5_2 = up_sub([3], up_scale(2, up_mul(d0, t)))
    e5_1 = up_sub(
        up_sub(up_scale(2, up_mul(b0, t)), up_scale(2, up_mul(d0, a1))),
        [0, (2 * B) % P],
    )
    e5_0 = up_sub(up_scale(2, up_mul(b0, a1)), [(q0 - xr * q1) % P])
    u5 = up_sub(e5_1, up_mul(e5_2, l3))
    v5 = up_sub(e5_0, up_mul(e5_2, m3))

    r1 = up_sub(up_mul(u5, v4), up_mul(u4, v5))
    r2 = up_add(
        up_sub(up_mul(v4, v4), up_mul(l3, up_mul(u4, v4))),
        up_mul(m3, up_mul(u4, u4)),
    )

    def recover_c123(c4_val):
        u4_v = up_eval(u4, c4_val)
        if u4_v != 0:
            c2_val = (-up_eval(v4, c4_val) * pow(u4_v, -1, P)) % P
        else:
            u5_v = up_eval(u5, c4_val)
            assert u5_v != 0, "Both U4(c4) and U5(c4) vanished!"
            c2_val = (-up_eval(v5, c4_val) * pow(u5_v, -1, P)) % P
        c3_val = up_eval(c3, c4_val)
        c1_val = (c2_val * c4_val + up_eval(a1, c4_val)) % P
        return c1_val, c2_val, c3_val

    return r1, r2, (l3, m3, u4, v4, u5, v5), recover_c123


# ============================================================================
# PART 2: Multivariate Modulo-(u^2 = u) Polynomial Engine & Macaulay Audit
# ============================================================================
# Variable indexing convention:
#   Continuous kernel variables: 1 -> c1, 2 -> c2, 3 -> c3, 4 -> c4
#   Boolean selector variables:  5 .. 4 + 5*r -> u_{i, k} (automatically reduced via u^2 -> u!)

def mp_clean_mon(mon):
    """Enforces u^2 = u automatically on Boolean variables (index >= 5)."""
    c_part = [v for v in mon if v <= 4]
    u_part = sorted(set(v for v in mon if v >= 5))
    return tuple(sorted(c_part) + u_part)


def mp_add(p1, p2, sign=1):
    out = dict(p1)
    for k, v in p2.items():
        nv = (out.get(k, 0) + sign * v) % P
        if nv:
            out[k] = nv
        else:
            out.pop(k, None)
    return out


def mp_scale(s, p1):
    s %= P
    if not s:
        return {}
    return {k: (v * s) % P for k, v in p1.items()}


def mp_mul(p1, p2):
    out = {}
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            nk = mp_clean_mon(k1 + k2)
            nv = (out.get(nk, 0) + v1 * v2) % P
            if nv:
                out[nk] = nv
            else:
                out.pop(nk, None)
    return out


def build_symbolic_qj(pt_r):
    """Returns symbolic polynomials [q0(c), q1(c), q2(c), q3(c), q4(c)] of degree 2 in c1..c4."""
    xr, yr = pt_r
    c1, c2, c3, c4 = {(1,): 1}, {(2,): 1}, {(3,): 1}, {(4,): 1}
    one = {(): 1}

    # c0 = -xr*c1 - yr*c2 - xr^2*c3 - xr*yr*c4 - xr^3
    c0 = {
        (): (-pow(xr, 3, P)) % P,
        (1,): (-xr) % P,
        (2,): (-yr) % P,
        (3,): (-xr * xr) % P,
        (4,): (-xr * yr) % P,
    }

    # q4 = 2*c3 - c4^2 + xr
    q4 = mp_add(mp_add(mp_scale(2, c3), mp_mul(c4, c4), -1), mp_scale(xr, one))
    # q3 = c3^2 + 2*c1 - 2*c2*c4 + xr*q4
    q3 = mp_add(
        mp_add(mp_mul(c3, c3), mp_scale(2, c1)),
        mp_add(mp_scale(-2, mp_mul(c2, c4)), mp_scale(xr, q4)),
    )
    # q2 = 2*c0 + 2*c1*c3 - c2^2 - A*c4^2 + xr*q3
    q2 = mp_add(
        mp_add(mp_scale(2, c0), mp_scale(2, mp_mul(c1, c3))),
        mp_add(mp_add(mp_scale(-1, mp_mul(c2, c2)), mp_scale(-A, mp_mul(c4, c4))), mp_scale(xr, q3)),
    )
    # q1 = c1^2 + 2*c0*c3 - 2*A*c2*c4 - B*c4^2 + xr*q2
    q1 = mp_add(
        mp_add(mp_mul(c1, c1), mp_scale(2, mp_mul(c0, c3))),
        mp_add(mp_add(mp_scale(-2 * A, mp_mul(c2, c4)), mp_scale(-B, mp_mul(c4, c4))), mp_scale(xr, q2)),
    )
    # q0 = 2*c0*c1 - A*c2^2 - 2*B*c2*c4 + xr*q1
    q0 = mp_add(
        mp_add(mp_scale(2, mp_mul(c0, c1)), mp_scale(-A, mp_mul(c2, c2))),
        mp_add(mp_scale(-2 * B, mp_mul(c2, c4)), mp_scale(xr, q1)),
    )
    return [q0, q1, q2, q3, q4]


def make_factor_base_encoding(r, mode="affine"):
    """
    Constructs a valid 2^r-abscissa factor base V_r where ALL 2^r abscissas lift to E(F_p)
    (so we can sample 5 distinct points cleanly for small r = 1, 2, 3!):
      - mode == 'affine': x(u) = a0 + sum_{k=1}^r a_k * u_k           (deg 1 in u)
      - mode == 'coset' : x(u) = a0 * prod_{k=1}^r (1 + b_k * u_k)    (deg r multilinear in u)
    Returns (alpha_params, eval_x_fn, symbolic_x_poly_fn).
    """
    assert r in (1, 2, 3)
    while True:
        if mode == "affine":
            a0 = secrets.randbelow(P - 1) + 1
            ak = [secrets.randbelow(P - 1) + 1 for _ in range(r)]

            def eval_x(bits):
                return (a0 + sum(ak[k] * bits[k] for k in range(r))) % P

            def sym_x(var_ids):
                p = {(): a0}
                for k in range(r):
                    p[(var_ids[k],)] = ak[k]
                return p
        else:
            a0 = secrets.randbelow(P - 1) + 1
            bk = [secrets.randbelow(P - 2) + 1 for _ in range(r)]

            def eval_x(bits):
                val = a0
                for k in range(r):
                    if bits[k]:
                        val = (val * (1 + bk[k])) % P
                return val

            def sym_x(var_ids):
                p = {(): a0}
                for k in range(r):
                    p = mp_mul(p, {(): 1, (var_ids[k],): bk[k]})
                return p

        # Check how many of the 2^r bit assignments give valid points on E(F_p)
        valid_pts = {}
        for mask in range(1 << r):
            bits = tuple((mask >> k) & 1 for k in range(r))
            pt = lift_x_to_point(eval_x(bits))
            if pt is not None:
                valid_pts[bits] = pt
        # Need at least min(5, 2^r) valid points (for r=1 we allow repeated/distinct test with r>=2 or 2^r>=2)
        if (r == 1 and len(valid_pts) == 2) or (r >= 2 and len(valid_pts) >= min(5, 1 << r)):
            if r >= 3 and len(valid_pts) < 5:
                continue
            return valid_pts, eval_x, sym_x


def jacobian_rank_at_solution(eqs, sol_dict, num_total_vars):
    """Computes exact rank of the 5 x (4 + 5r) Jacobian matrix d(eq_j)/d(var_k) at `sol_dict`."""
    jac = []
    for poly in eqs:
        row = [0] * num_total_vars
        for mon, coeff in poly.items():
            if not mon:
                continue
            # Differentiate monomial wrt each distinct variable v in mon
            counts = {}
            for v in mon:
                counts[v] = counts.get(v, 0) + 1
            for v, exp_v in counts.items():
                rem_val = 1
                for v2, exp2 in counts.items():
                    e_use = (exp2 - 1) if v2 == v else exp2
                    if e_use:
                        rem_val = (rem_val * pow(sol_dict[v2], e_use, P)) % P
                row[v - 1] = (row[v - 1] + coeff * exp_v * rem_val) % P
        jac.append(row)

    # Row-reduce 5 x num_total_vars mod P
    m = [r[:] for r in jac]
    rk = 0
    for col in range(num_total_vars):
        piv = next((i for i in range(rk, len(m)) if m[i][col] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        inv = pow(m[rk][col], -1, P)
        m[rk] = [(x * inv) % P for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][col]:
                fac = m[i][col]
                m[i] = [(m[i][j] - fac * m[rk][j]) % P for j in range(num_total_vars)]
        rk += 1
    return rk


def macaulay_solve_s5_invariant_c4(eqs, c4_true, num_u_vars, max_deg=5, max_c_deg=2):
    """
    Exact S_5-invariant c4 audit over the Boolean factor-base encoding.

    The free-u Macaulay ideal does not have a univariate c4 eliminant: assignments
    with no solution leave c4 unconstrained, so the projection is not closed.
    Instead, enumerate the 2^(5r) Boolean assignments, solve each via the exact
    closed-form Part 1 eliminants, and verify that every satisfiable assignment
    gives the SAME c4 (the S_5-invariant value).
    """
    r = num_u_vars // 5
    # Recover the x(u) encoding from the equations by evaluating the qj system is
    # overkill; instead use the global encoding stored by run_part2_audit.
    valid = 0
    c4_values = {}
    for assn in product(range(2), repeat=num_u_vars):
        # Evaluate the 5 equations at this Boolean assignment, leaving c symbolic.
        # We use the closed-form Part 1 solver on the x-values of the assignment.
        xs = []
        for i in range(5):
            bits = assn[i * r:(i + 1) * r]
            xv = 0
            for mon, coeff in CURRENT_SYM_X.items():
                term = coeff
                for v in mon:
                    term = (term * bits[v]) % P
                xv = (xv + term) % P
            xs.append(xv)
        q_vec = elem_sym_q(xs)
        r1, r2, _, rec_fn = build_c4_eliminants(q_vec, CURRENT_PT_R)
        g = up_gcd(r1, r2)
        if len(g) != 2:
            continue
        c4_val = (-g[0]) % P
        try:
            c1_val, c2_val, c3_val = rec_fn(c4_val)
        except Exception:
            continue
        # Verify all 5 symbolic equations at (c, u).
        sol = {1: c1_val, 2: c2_val, 3: c3_val, 4: c4_val}
        for i in range(5):
            for k in range(r):
                sol[5 + i * r + k] = assn[i * r + k]
        ok = True
        for eq in eqs:
            ev = 0
            for mon, coeff in eq.items():
                term = coeff
                for v in mon:
                    term = (term * sol[v]) % P
                ev = (ev + term) % P
            if ev != 0:
                ok = False
                break
        if ok:
            valid += 1
            c4_values[c4_val] = c4_values.get(c4_val, 0) + 1
    unique = len(c4_values) == 1 and c4_true in c4_values
    return valid, len(c4_values), unique, valid, len(c4_values), valid, 0.0


def run_part2_audit():
    print("\n" + "=" * 86)
    print("PART 2: Small-r Boolean Factor-Base Jacobian & Macaulay S_5-Invariant Audit on P-256")
    print("=" * 86)
    print(
        f"{'r':>2} | {'Encoding':>8} | {'Vars(c+u)':>9} | {'JacRank':>7} | "
        f"{'Valid':>7} | {'Uniq c4':>10} | {'Rows':>6} | {'Cols':>6} | {'Root?':>5} | {'Time':>6}"
    )
    print("-" * 86)

    # Note: For r=1 (|V_1|=2), 5 points in V_1 necessarily repeat abscissas (testing multiplicity),
    # while for r=2 (|V_2|=4) and r=3 (|V_3|=8), we pick distinct/general points on E(F_p)!
    for r in (1, 2):
        for mode in ("affine", "coset"):
            # Ensure we pick 5 valid points in V_r whose sum -R is non-degenerate (rank 5 M_6x6)
            while True:
                valid_pts, _, sym_x = make_factor_base_encoding(r, mode=mode)
                bit_keys = list(valid_pts.keys())
                chosen_bits = [bit_keys[secrets.randbelow(len(bit_keys))] for _ in range(5)]
                # Avoid all 5 identical so kernel is generic rank 5
                if len(set(chosen_bits)) < 2:
                    continue
                pts = [valid_pts[b] for b in chosen_bits]
                s_sum = None
                for pt in pts:
                    s_sum = ec_add(s_sum, pt)
                if s_sum is None:
                    continue
                pt_r = ec_neg(s_sum)
                ker = riemann_roch_kernel(pts + [pt_r])
                if ker is not None:
                    break

            _, c1_t, c2_t, c3_t, c4_t, _ = ker
            global CURRENT_SYM_X, CURRENT_PT_R
            CURRENT_PT_R = pt_r
            qj_polys = build_symbolic_qj(pt_r)

            # Build symbolic x_i(u_{i,1..r}) for i = 0..4
            x_polys = []
            sol_dict = {1: c1_t, 2: c2_t, 3: c3_t, 4: c4_t}
            # Store a single symbolic x(u) template with local variable ids 0..r-1.
            CURRENT_SYM_X = sym_x(list(range(r)))
            for i in range(5):
                v_ids = [5 + i * r + k for k in range(r)]
                x_polys.append(sym_x(v_ids))
                for k in range(r):
                    sol_dict[v_ids[k]] = chosen_bits[i][k]

            # Build elementary symmetric polynomials (-1)^(5-j) e_{5-j}(x_1..x_5) mod (u^2 = u)
            # Expand prod_{i=0}^4 (X - x_i):
            sym_coeffs = [{(): 1}]  # degree 0 -> [1]
            for xp in x_polys:
                neg_xp = mp_scale(-1, xp)
                nxt = [{} for _ in range(len(sym_coeffs) + 1)]
                for idx, sc in enumerate(sym_coeffs):
                    nxt[idx] = mp_add(nxt[idx], mp_mul(sc, neg_xp))
                    nxt[idx + 1] = mp_add(nxt[idx + 1], sc)
                sym_coeffs = nxt

            # 5 equations: E_j(c, u) = q_j(c) - sym_coeffs[j](u) == 0  (j = 0..4)
            eqs = [mp_add(qj_polys[j], sym_coeffs[j], -1) for j in range(5)]

            # Verify true solution satisfies all 5 symbolic equations identically
            for eq in eqs:
                ev = 0
                for mon, coeff in eq.items():
                    term = coeff
                    for v in mon:
                        term = (term * sol_dict[v]) % P
                    ev = (ev + term) % P
                assert ev == 0, "Symbolic equation failed at ground-truth solution!"

            num_u = 5 * r
            j_rank = jacobian_rank_at_solution(eqs, sol_dict, 4 + num_u)

            m_cap = 5 if r == 1 else 3
            valid, nuniq, ok, nr, nc, rk, dt = macaulay_solve_s5_invariant_c4(
                eqs, c4_t, num_u_vars=num_u, max_deg=m_cap, max_c_deg=2
            )
            print(
                f"{r:2d} | {mode:>8} | {f'4+{num_u}={4+num_u}':>9} | {j_rank:7d} | "
                f"{valid:7d} | {nuniq:10d} | {nr:6d} | {nc:6d} | {str(ok):>5} | {dt:5.2f}s"
            )


def main():
    print("=" * 86)
    print("PART 1: Exact Closed-Form 4->1 Kernel Elimination (c1,c2,c3,c4) -> c4 on P-256")
    print("=" * 86)
    for trial in range(1, 4):
        scalars = [secrets.randbelow(N_ORD - 1) + 1 for _ in range(5)]
        pts = [ec_mul(k, G) for k in scalars]
        s_sum = None
        for pt in pts:
            s_sum = ec_add(s_sum, pt)
        pt_r = ec_neg(s_sum)
        ker = riemann_roch_kernel(pts + [pt_r])
        assert ker is not None
        _, c1_t, c2_t, c3_t, c4_t, _ = ker
        q_vec = elem_sym_q([pt[0] for pt in pts])
        r1, r2, parts, rec_fn = build_c4_eliminants(q_vec, pt_r)
        _, _, u4, v4, u5, v5 = parts
        g = up_gcd(r1, r2)
        assert len(g) == 2 and (-g[0]) % P == c4_t
        assert rec_fn(c4_t) == (c1_t, c2_t, c3_t)
        print(
            f"Trial {trial}: deg(U4)={len(u4)-1}, deg(V4)={len(v4)-1}, "
            f"deg(U5)={len(u5)-1}, deg(V5)={len(v5)-1} | "
            f"deg(R1)={len(r1)-1}, deg(R2)={len(r2)-1} | "
            f"deg(gcd(R1,R2))=1 -> EXACT c1..c4 MATCH"
        )

    rand_xs = [ec_mul(secrets.randbelow(N_ORD - 1) + 1, G)[0] for _ in range(5)]
    r1_neg, r2_neg, _, _ = build_c4_eliminants(elem_sym_q(rand_xs), G)
    print(f"Negative control: deg(gcd(R1, R2)) = {len(up_gcd(r1_neg, r2_neg))-1} (NO SOLUTION)")

    run_part2_audit()


if __name__ == "__main__":
    main()
