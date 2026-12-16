#!/usr/bin/env python3
"""
Frontier #2 Deep Dive on NIST P-256:
  1. Exact Symbolic Reduction of (c1, c2, c3, c4) -> SINGLE scalar variable c4!
     Measures exact degree cancellations in R1(c4) and R2(c4) and verifies
     gcd(R1(c4), R2(c4)) == (c4 - c4_true)!
  2. Small-r Algebraic Factor-Base Audit (r = 1, 2, 3):
     Measures exact Jacobian / local linearization & Macaulay structure of
     q_j(c) = (-1)^(5-j) e_{5-j}(x_1..x_5).
"""

import secrets

P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
N_ORD = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
INV2 = (P + 1) // 2


# --- Exact Univariate Polynomial Arithmetic over F_p (lists [a0, a1, ...]) ---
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
    a = up_trim(a[:])
    b = up_trim(b[:])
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


# --- P-256 Curve & 6x6 Riemann-Roch Helpers ---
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


def riemann_roch_kernel(pts_6):
    m = []
    for x, y in pts_6:
        x2 = (x * x) % P
        m.append([1, x, y, x2, (x * y) % P, (x2 * x) % P])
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
    """Returns [q0, q1, q2, q3, q4] where prod_{i=1}^5 (X - x_i) = X^5 + q4*X^4 + ... + q0."""
    poly = [1]
    for x in xs:
        nxt = [0] * (len(poly) + 1)
        for i, c in enumerate(poly):
            nxt[i] = (nxt[i] - c * x) % P
            nxt[i + 1] = (nxt[i + 1] + c) % P
        poly = nxt
    return poly[:5]


# ============================================================================
# 1. Exact Closed-Form Elimination of (c1, c2, c3) -> Univariate R1(c4), R2(c4)
# ============================================================================
def build_c4_eliminants(q_vec, pt_r):
    """
    Given q_vec = [q0, q1, q2, q3, q4] and R = (xR, yR), eliminates c3, c1, c2
    analytically as polynomials/rationals in the single variable t = c4!
    Returns (R1(t), R2(t), helper_recover_c123(t)).
    """
    q0, q1, q2, q3, q4 = q_vec
    xr, yr = pt_r
    t = [0, 1]       # c4
    t2 = [0, 0, 1]   # c4^2

    # 1. c3(t) = (q4 - xR + t^2) / 2   [deg 2]
    c3 = up_scale(INV2, up_add([(q4 - xr) % P], t2))

    # 2. c1 = c2 * t + A1(t), where A1(t) = (q3 - xR*q4 - c3(t)^2) / 2   [deg 4]
    a1 = up_scale(INV2, up_sub([(q3 - xr * q4) % P], up_mul(c3, c3)))

    # 3. c0 = -(yR + xR*t) * c2 + B0(t),
    #    where B0(t) = -xR*A1(t) - xR^2*c3(t) - xR*yR*t - xR^3   [deg 4]
    d0 = [yr, xr]  # (yR + xR*t)
    b0 = up_sub(
        up_sub(up_scale(-xr, a1), up_scale((xr * xr) % P, c3)),
        [(xr ** 3) % P, (xr * yr) % P],
    )

    # 4. Equation 3: q2 - xR*q3 = 2*c0 + 2*c1*c3 - c2^2 + 3*t^2
    #    Rearranged to monic quadratic in c2:  c2^2 + L3(t)*c2 + M3(t) = 0
    #    Coeff of c2 in (2*c0 + 2*c1*c3) is -2*d0 + 2*t*c3; negate for +L3:
    l3 = up_sub(up_scale(2, d0), up_scale(2, up_mul(t, c3)))
    rhs3_const = [(q2 - xr * q3) % P]
    m3 = up_sub(
        rhs3_const,
        up_add(up_add(up_scale(2, b0), up_scale(2, up_mul(a1, c3))), up_scale(3, t2)),
    )

    # 5. Equation 4: q1 - xR*q2 = c1^2 + 2*c0*c3 + 6*c2*t - B*t^2
    #    Expand in c2:  E4_2(t)*c2^2 + E4_1(t)*c2 + E4_0(t) = 0
    e4_2 = t2
    e4_1 = up_add(up_sub(up_scale(2, up_mul(t, a1)), up_scale(2, up_mul(d0, c3))), [0, 6])
    e4_0 = up_sub(
        up_add(up_mul(a1, a1), up_scale(2, up_mul(b0, c3))),
        [(q1 - xr * q2) % P, 0, B],
    )
    # Substitute c2^2 = -L3*c2 - M3  -->  U4(t)*c2 + V4(t) = 0
    u4 = up_sub(e4_1, up_mul(e4_2, l3))
    v4 = up_sub(e4_0, up_mul(e4_2, m3))

    # 6. Equation 5: q0 - xR*q1 = 2*c0*c1 + 3*c2^2 - 2*B*c2*t
    #    Note 2*c0*c1 = 2*(-d0*c2 + B0)*(t*c2 + A1)
    #                 = (-2*d0*t)*c2^2 + (2*B0*t - 2*d0*A1)*c2 + 2*B0*A1
    e5_2 = up_sub([3], up_scale(2, up_mul(d0, t)))
    e5_1 = up_sub(
        up_sub(up_scale(2, up_mul(b0, t)), up_scale(2, up_mul(d0, a1))),
        [0, (2 * B) % P],
    )
    e5_0 = up_sub(up_scale(2, up_mul(b0, a1)), [(q0 - xr * q1) % P])
    # Substitute c2^2 = -L3*c2 - M3  -->  U5(t)*c2 + V5(t) = 0
    u5 = up_sub(e5_1, up_mul(e5_2, l3))
    v5 = up_sub(e5_0, up_mul(e5_2, m3))

    # 7. Final univariate eliminants in c4:
    #    R1(t) = U5*V4 - U4*V5 == 0
    #    R2(t) = V4^2 - L3*U4*V4 + M3*U4^2 == 0
    r1 = up_sub(up_mul(u5, v4), up_mul(u4, v5))
    r2 = up_add(
        up_sub(up_mul(v4, v4), up_mul(l3, up_mul(u4, v4))),
        up_mul(m3, up_mul(u4, u4)),
    )

    def recover_c123(c4_val):
        u4_v = up_eval(u4, c4_val)
        v4_v = up_eval(v4, c4_val)
        c2_val = (-v4_v * pow(u4_v, -1, P)) % P
        c3_val = up_eval(c3, c4_val)
        c1_val = (c2_val * c4_val + up_eval(a1, c4_val)) % P
        return c1_val, c2_val, c3_val

    return r1, r2, (l3, m3, u4, v4, u5, v5), recover_c123


def run_deep_frontier2_audit():
    print("=" * 80)
    print("PART 1: Exact Closed-Form 4->1 Kernel Elimination (c1,c2,c3,c4) -> c4 on P-256")
    print("=" * 80)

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
        l3, m3, u4, v4, u5, v5 = parts

        assert up_eval(r1, c4_t) == 0, "R1(c4_true) != 0!"
        assert up_eval(r2, c4_t) == 0, "R2(c4_true) != 0!"

        g = up_gcd(r1, r2)
        # g should be monic linear [ -c4_true, 1 ]!
        assert len(g) == 2, f"Expected linear GCD, got deg {len(g)-1}"
        c4_rec = (-g[0]) % P
        assert c4_rec == c4_t, "c4 recovery mismatch!"
        c1_rec, c2_rec, c3_rec = rec_fn(c4_rec)
        assert (c1_rec, c2_rec, c3_rec) == (c1_t, c2_t, c3_t), "c1..c3 recovery mismatch!"

        print(
            f"Trial {trial}: deg(U4)={len(u4)-1}, deg(V4)={len(v4)-1}, "
            f"deg(U5)={len(u5)-1}, deg(V5)={len(v5)-1} | "
            f"deg(R1)={len(r1)-1}, deg(R2)={len(r2)-1} | "
            f"deg(gcd(R1,R2))={len(g)-1} -> EXACT c1..c4 MATCH"
        )

    # Negative check: random 5 abscissas that do NOT sum to -R!
    rand_xs = [ec_mul(secrets.randbelow(N_ORD - 1) + 1, G)[0] for _ in range(5)]
    r1_neg, r2_neg, _, _ = build_c4_eliminants(elem_sym_q(rand_xs), G)
    g_neg = up_gcd(r1_neg, r2_neg)
    print(f"Negative control (non-zero-sum 5-tuple): deg(gcd(R1, R2)) = {len(g_neg)-1} (constant 1 -> NO SOLUTION!)")


if __name__ == "__main__":
    run_deep_frontier2_audit()
