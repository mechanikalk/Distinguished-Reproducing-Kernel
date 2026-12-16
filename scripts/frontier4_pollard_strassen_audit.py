#!/usr/bin/env python3
"""
Frontier #4 Audit on NIST P-256:
Pollard-Strassen Subset-Product Polynomial H_r(X) = prod_{j=0}^{2^r - 1} (X - x([2j+1]G))
  1. Verifies the exact quadratic-correspondence resultant recurrence H_{r-1} -> H_r.
  2. Measures Berlekamp-Massey linear complexity in Monomial AND Chebyshev (a=-3 torus) bases.
  3. Measures Newton power-sum sequence linear complexity / Hankel rank.
  4. Tests for hidden Holonomic / Linear-ODE / P-recursive compression (Wronskian nullspace)
     against Chebyshev T_{2^r}(X/2) positive control!
Dependency-free Python 3.8+ script.
"""

import time

# NIST P-256 Parameters
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
N_ORD = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE3C33576B315ECECBB6406837BF51F5
    if False
    else 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
INV2 = (P + 1) // 2


# ============================================================================
# 1. Exact P-256 Curve & Polynomial Arithmetic over F_p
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


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] = (out[i + j] + ai * bj) % P
    return out


def poly_eval(poly, x):
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % P
    return acc


def build_product_tree(roots):
    """Builds monic prod_{r in roots} (X - r) via balanced product tree."""
    layer = [[(-r) % P, 1] for r in roots]
    while len(layer) > 1:
        nxt = []
        for i in range(0, len(layer), 2):
            if i + 1 < len(layer):
                nxt.append(poly_mul(layer[i], layer[i + 1]))
            else:
                nxt.append(layer[i])
        layer = nxt
    return layer[0]


# ============================================================================
# 2. Exact Verification of Quadratic-Branch Resultant Recurrence H_{r-1} -> H_r
# ============================================================================
def eval_hr_via_correspondence_step(h_prev, xi_r, y_pr, pt_x):
    """
    Evaluates H_r(X) at X = x(pt_x) WITHOUT knowing the roots of H_r,
    purely from H_{r-1} and the 2-branch Semaev correspondence alpha_+(X), alpha_-(X):
        H_r(X) / tilde_kappa_r = (X - xi_r)^(2^r) * H_{r-1}(alpha_+(X)) * H_{r-1}(alpha_-(X))
    """
    x_val, y_val = pt_x
    deg_r = 2 * (len(h_prev) - 1)
    dx = (x_val - xi_r) % P
    inv_dx2 = pow((dx * dx) % P, -1, P)

    # For P=(xi_r,y_pr), Q=(x_val,y_val), the two x-coordinates
    #   alpha_+- = x(P + Q), x(P - Q)
    # are the roots of T^2 - S*T + R, where (with d = x_val - xi_r)
    #   S = 2*((x*xi + A)(x+xi) + 2B) / d^2
    #   R = (y^2-y_pr^2)^2/d^4 - (x+xi)*S - (x+xi)^2.
    inv_dx4 = (inv_dx2 * inv_dx2) % P
    s_num = (2 * ((x_val * xi_r + A) * (x_val + xi_r) + 2 * B)) % P
    s_sum = (s_num * inv_dx2) % P
    r_prod = (
        (y_val * y_val - y_pr * y_pr) ** 2 * inv_dx4
        - (x_val + xi_r) * (s_sum + 2 * (x_val + xi_r))
        + (x_val + xi_r) ** 2
    ) % P
    disc = (s_sum * s_sum - 4 * r_prod) % P
    # P ≡ 3 (mod 4), so sqrt(disc) = disc^((P+1)/4).
    sqrt_disc = pow(disc, (P + 1) // 4, P)
    inv2 = (P + 1) // 2
    alpha_plus = ((s_sum + sqrt_disc) * inv2) % P
    alpha_minus = ((s_sum - sqrt_disc) * inv2) % P

    v_plus = poly_eval(h_prev, alpha_plus)
    v_minus = poly_eval(h_prev, alpha_minus)
    return (pow(dx, deg_r, P) * v_plus % P) * v_minus % P


# ============================================================================
# 3. Exact Berlekamp-Massey Linear Complexity over F_p
# ============================================================================
def berlekamp_massey_fp(seq):
    """
    Returns exact minimal LFSR length L over F_p generating `seq`.
    For a random sequence of length M, E[L] == M / 2.
    """
    c = [1]
    b = [1]
    l_len = 0
    m = 1
    b_val = 1
    for n_idx, s_n in enumerate(seq):
        d = s_n % P
        for i in range(1, l_len + 1):
            d = (d + c[i] * seq[n_idx - i]) % P
        if d == 0:
            m += 1
        elif 2 * l_len <= n_idx:
            t = c[:]
            coef = (d * pow(b_val, -1, P)) % P
            need = len(b) + m
            if len(c) < need:
                c.extend([0] * (need - len(c)))
            for i in range(len(b)):
                c[i + m] = (c[i + m] - coef * b[i]) % P
            l_len = n_idx + 1 - l_len
            b = t
            b_val = d
            m = 1
        else:
            coef = (d * pow(b_val, -1, P)) % P
            need = len(b) + m
            if len(c) < need:
                c.extend([0] * (need - len(c)))
            for i in range(len(b)):
                c[i + m] = (c[i + m] - coef * b[i]) % P
            m += 1
    return l_len


# ============================================================================
# 4. Monomial -> Scaled Chebyshev Basis T_k(X/2) Conversion (Torus z^k + z^{-k})
# ============================================================================
def build_scaled_chebyshev_basis(max_deg):
    """
    Builds C_k(X) = 2 * T_k(X / 2) in F_p[X] so that for X = z + z^{-1}, C_k(X) = z^k + z^{-k}:
      C_0(X) = 2 (we use normalized C_0 = 1), C_1(X) = X, C_2(X) = X^2 - 2,
      C_{k}(X) = X * C_{k-1}(X) - C_{k-2}(X)  [MONIC of degree k for all k >= 1!].
    """
    basis = [[1], [0, 1]]
    if max_deg >= 2:
        basis.append([(-2) % P, 0, 1])
    for k in range(3, max_deg + 1):
        prev1 = basis[k - 1]
        prev2 = basis[k - 2]
        # X * prev1 - prev2
        cur = [0] + prev1[:]
        for i, v in enumerate(prev2):
            cur[i] = (cur[i] - v) % P
        basis.append(cur)
    return basis


def to_chebyshev_torus_coeffs(poly, cheb_basis):
    """Expresses `poly` uniquely as sum_{k=0}^D c_k * C_k(X) via top-down monic subtraction."""
    rem = poly[:]
    d = len(rem) - 1
    coeffs = [0] * (d + 1)
    for k in range(d, -1, -1):
        lead = rem[k] % P
        coeffs[k] = lead
        if lead:
            ck = cheb_basis[k]
            for i in range(k + 1):
                rem[i] = (rem[i] - lead * ck[i]) % P
    return coeffs


# ============================================================================
# 5. Newton Power Sums s_1 .. s_K from Monic Polynomial via Newton's Identities
# ============================================================================
def newton_power_sums(monic_poly, num_sums):
    """
    Given monic H(X) = X^D + a_{D-1} X^{D-1} + ... + a_0, computes power sums
    s_k = sum_{roots} r^k (mod P) for k = 1 .. num_sums in O(D * num_sums).
    """
    d = len(monic_poly) - 1
    # e_m = (-1)^m * a_{D - m} for 1 <= m <= D
    e = [0] * (d + 1)
    for m in range(1, d + 1):
        val = monic_poly[d - m]
        e[m] = (-val) % P if (m & 1) else val % P

    s = [0] * (num_sums + 1)
    for k in range(1, num_sums + 1):
        acc = 0
        lim = min(k - 1, d)
        for j in range(1, lim + 1):
            acc = (acc + ((-1) ** (j - 1)) * e[j] * s[k - j]) % P
        if k <= d:
            acc = (acc + ((-1) ** (k - 1)) * k * e[k]) % P
        s[k] = acc % P
    return s[1:]


# ============================================================================
# 6. Exact Holonomic / Linear-ODE Annihilator Test: sum_{j=0}^m C_j(X) H^{(j)}(X) == 0
# ============================================================================
def poly_deriv(poly):
    if len(poly) <= 1:
        return [0]
    return [(i * poly[i]) % P for i in range(1, len(poly))]


def has_nontrivial_ode(poly, max_order=2, max_coeff_deg=3):
    """
    Tests whether there exist polynomials C_0(X)..C_m(X) (not all zero) with deg(C_j) <= d
    such that sum_{j=0}^m C_j(X) * poly^{(j)}(X) == 0 identically in F_p[X]!
    Note: Total free parameters = (m + 1) * (d + 1); total polynomial equations = deg(poly) + d + 1.
    When (m + 1)*(d + 1) <= deg(poly) + d, a generic polynomial has NO solution (nullity == 0),
    whereas holonomic polynomials (like Chebyshev C_D(X) at m=2, d=2!) have nullity >= 1 for ALL D!
    """
    deg_p = len(poly) - 1
    num_params = (max_order + 1) * (max_coeff_deg + 1)
    num_eqs = deg_p + max_coeff_deg + 1
    assert num_params < num_eqs, "Underdetermined ODE parameter budget (trivial nullspace)!"

    derivs = [poly[:]]
    for _ in range(max_order):
        derivs.append(poly_deriv(derivs[-1]))

    # Build matrix M of size num_eqs x num_params
    mat = [[0] * num_params for _ in range(num_eqs)]
    col = 0
    for j in range(max_order + 1):
        dj = derivs[j]
        for p_pow in range(max_coeff_deg + 1):
            for i, val in enumerate(dj):
                if val:
                    mat[i + p_pow][col] = (mat[i + p_pow][col] + val) % P
            col += 1

    # Compute exact rank over F_p
    rk = 0
    for c in range(num_params):
        piv = next((r for r in range(rk, num_eqs) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = pow(mat[rk][c], -1, P)
        mat[rk] = [(v * inv) % P for v in mat[rk]]
        for r in range(num_eqs):
            if r != rk and mat[r][c]:
                fac = mat[r][c]
                mat[r] = [(mat[r][k] - fac * mat[rk][k]) % P for k in range(num_params)]
        rk += 1

    nullity = num_params - rk
    return nullity, num_params, num_eqs


# ============================================================================
# 7. Main Frontier #4 Audit Suite
# ============================================================================
def main():
    print("=" * 90)
    print("FRONTIER #4: Pollard-Strassen Subset-Product Polynomial H_r(X) SLP & Holonomic Audit")
    print("=" * 90)

    # Precompute odd multiples [1]G, [3]G, ..., [1023]G in O(512) additions
    max_r = 8  # deg = 2^8 = 256 (fast exact rank & BM audit in < 3s!)
    max_odd_count = 1 << max_r
    two_g = ec_add(G, G)
    odd_x = []
    cur = G
    for _ in range(max_odd_count):
        odd_x.append(cur[0])
        cur = ec_add(cur, two_g)

    cheb_basis = build_scaled_chebyshev_basis(1 << max_r)

    # 1. Verify exact 2-branch Semaev resultant recurrence H_{r-1} -> H_r!
    h_polys = {}
    for r in range(0, max_r + 1):
        h_polys[r] = build_product_tree(odd_x[: (1 << r)])

    test_pt_a = ec_mul(1234567, G)
    test_pt_b = ec_mul(7654321, G)
    for r in range(1, 6):
        pr = ec_mul(1 << r, G)
        # Ratio H_r(X) / rhs(X) must be a constant kappa_r independent of X!
        rhs_a = eval_hr_via_correspondence_step(h_polys[r - 1], pr[0], pr[1], test_pt_a)
        rhs_b = eval_hr_via_correspondence_step(h_polys[r - 1], pr[0], pr[1], test_pt_b)
        lhs_a = poly_eval(h_polys[r], test_pt_a[0])
        lhs_b = poly_eval(h_polys[r], test_pt_b[0])
        kap_a = (lhs_a * pow(rhs_a, -1, P)) % P
        kap_b = (lhs_b * pow(rhs_b, -1, P)) % P
        assert kap_a == kap_b, f"Functional equation mismatch at r={r}!"
    print("[1] Exact 2-Branch Semaev Resultant Functional Equation H_{r-1} -> H_r: VERIFIED (r = 1..5)\n")

    # 2. Positive Controls:
    #    - Chebyshev C_{64}(X): satisfies (X^2 - 4)*C'' + X*C' - D^2*C == 0 (order=2, deg=2 -> nullity >= 1!)
    pos_null, pos_params, pos_eqs = has_nontrivial_ode(cheb_basis[64], max_order=2, max_coeff_deg=2)
    assert pos_null >= 1, "Chebyshev ODE positive control failed!"
    print(
        f"[2] Positive Control — Chebyshev Torus Polynomial C_64(X) = z^64 + z^-64:\n"
        f"    Order-2, Deg-2 ODE Nullity = {pos_null} (Params={pos_params} << Eqs={pos_eqs}) -> HOLONOMIC HIT!\n"
    )

    # 3. Full Compression Table for H_r(X) across r = 2 .. 8 (Degrees 4 .. 256)
    print(
        f"{'r':>2} | {'Deg 2^r':>7} | {'BM(Monom)':>9} | {'BM(Cheb)':>8} | "
        f"{'BM(PowerSums 2D)':>16} | {'ODE(m=3,d=4) Nullity':>20} | {'Time':>6}"
    )
    print("-" * 90)

    for r in range(2, max_r + 1):
        t0 = time.time()
        deg = 1 << r
        hr = h_polys[r]

        # Monomial coefficient BM linear complexity (expected ~ (deg+1)//2 for incompressible poly)
        bm_mon = berlekamp_massey_fp(hr)

        # Chebyshev-torus basis coefficient BM linear complexity
        cheb_c = to_chebyshev_torus_coeffs(hr, cheb_basis)
        bm_cheb = berlekamp_massey_fp(cheb_c)

        # Newton power sums s_1 .. s_{2*deg}: Kronecker / Hankel rank == BM(s_1..s_{2*deg}) == deg!
        psums = newton_power_sums(hr, 2 * deg)
        bm_ps = berlekamp_massey_fp(psums)

        # Holonomic ODE search (only meaningful once num_params = 4*5 = 20 < deg + 5, i.e., deg >= 16!)
        if deg >= 32:
            null_ode, n_par, n_eq = has_nontrivial_ode(hr, max_order=3, max_coeff_deg=4)
            ode_str = f"{null_ode} (20/{n_eq})"
        else:
            ode_str = "n/a (deg<32)"

        dt = time.time() - t0
        print(
            f"{r:2d} | {deg:7d} | {f'{bm_mon}/{deg//2+1}':>9} | {f'{bm_cheb}/{deg//2+1}':>8} | "
            f"{f'{bm_ps}/{deg}':>16} | {ode_str:>20} | {dt:5.2f}s"
        )


if __name__ == "__main__":
    main()
