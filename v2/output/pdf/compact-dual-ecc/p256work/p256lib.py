"""Small, dependency-free P-256 arithmetic and structure helpers."""
P = int('FFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF', 16)
N = int('FFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551', 16)
B = int('5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B', 16)
GX = int('6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296', 16)
GY = int('4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5', 16)
G = (GX, GY)
A = -3
TAU = P + 1 - N
D = 4*P - TAU*TAU


def inv(a, m=P):
    return pow(a % m, m - 2, m)


def add(P1, Q, a=A, b=B, m=P):
    if P1 is None:
        return Q
    if Q is None:
        return P1
    x, y = P1
    u, v = Q
    if x == u:
        if (y + v) % m == 0:
            return None
        slope = (3*x*x + a) * inv(2*y, m) % m
    else:
        slope = (v - y) * inv(u - x, m) % m
    xr = (slope*slope - x - u) % m
    return xr, (slope*(x - xr) - y) % m


def mul(k, Pt=G, a=A, b=B, m=P):
    if k < 0:
        if Pt is None:
            return None
        return mul(-k, (Pt[0], (-Pt[1]) % m), a, b, m)
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = add(R, Q, a, b, m)
        Q = add(Q, Q, a, b, m)
        k >>= 1
    return R


def on_curve(Pt, a=A, b=B, m=P):
    if Pt is None:
        return True
    x, y = Pt
    return (y*y - x*x*x - a*x - b) % m == 0


def chi(a, m=P):
    return pow(a % m, (m - 1)//2, m)


def cbrt_char(a, m=P):
    return pow(a % m, (m - 1)//3, m)


def is_square(a, m=P):
    return chi(a, m) == 1


def is_cube(a, m=P):
    return cbrt_char(a, m) == 1


def sqrt(a, m=P):
    """For p = 3 mod 4 only."""
    assert m % 4 == 3
    r = pow(a % m, (m + 1)//4, m)
    return r if r*r % m == a % m else None


def omega(m=P):
    w = pow(2, (m - 1)//3, m)
    x = 2
    while w == 1:
        x += 1
        w = pow(x, (m - 1)//3, m)
    return w


W = omega()
W2 = W*W % P
DELTA = (W2 - W) % P
assert DELTA*DELTA % P == (-3) % P


def z_of_x(x):
    s2 = (x*x - 4) % P
    if chi(s2) != 1:
        return None
    s = sqrt(s2)
    return (x + s) * inv(2) % P


def point_from_z(z):
    x = (z + inv(z)) % P
    rhs = (pow(z, 3, P) + pow(z, P - 4, P) + B) % P
    if chi(rhs) != 1:
        return None
    y = sqrt(rhs)
    if y is None:
        return None
    return x, y


def chord_partners(x):
    assert x not in (2, P - 2)
    # Returns the two other abscissas on the same horizontal line.
    s2 = (3*(4 - x*x)) % P
    if chi(s2) != 1:
        return None
    s = sqrt(s2)
    return ((-x + s) * inv(2) % P, (-x - s) * inv(2) % P)


def hessian_mu(Pt):
    x, y = Pt
    return (x*x*x + y*y*y + 1) * inv(3*x*y) % P


def j_invariant(a, b, m=P):
    return (-48*a)**3 * inv((-16*(4*a**3 + 27*b*b)) % m, m) % m


# Correct 3-isogeny data
R3 = 108494815539227526261591756460669585469668810667962802221946703900438636945563
AP = 69813713139673779928897632679399297923312904910852909497923264316660085700227
BP = 46459849483693785433638644630303853891775023127090599264446658487217616473547
T3 = 6*R3*R3 - 6
W3 = 10*R3**3 - 18*R3 + 4*B
FR = R3**3 - 3*R3 + B
assert AP == (A - 5*T3) % P
assert BP == (B - 7*W3) % P


def phi(Pt):
    if Pt is None:
        return None
    x, y = Pt
    Nx = (x*(x - R3)**2 + T3*(x - R3) + 4*FR) % P
    Np = 3*x*x - 4*R3*x + R3*R3 + T3
    M = Np*(x - R3)**2 - 2*Nx*(x - R3)
    X = Nx * inv((x - R3)**2) % P
    Y = y * M % P * inv((x - R3)**4) % P
    return X, Y


def add_p(P1, Q):
    return add(P1, Q, AP, BP, P)


def mul_p(k, Pt):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = add_p(R, Q)
        Q = add_p(Q, Q)
        k >>= 1
    return R


def check_basics():
    assert on_curve(G)
    assert mul(N) is None
    assert mul(N - 1) == (GX, P - GY)
    assert phi(G) is not None and on_curve(phi(G), AP, BP)
    assert mul_p(N, phi(G)) is None
    assert (B*B - 4) % P == pow(26793394747384301176816197482992819680445815685675400079375036076621395266004, 6, P)
    assert chi(B - 2) == chi(B + 2) == P - 1
    assert chi(GX - 2) == chi(GX + 2) == P - 1
    return True


if __name__ == '__main__':
    print('basics', check_basics())
    print('p bits', P.bit_length(), 'n bits', N.bit_length())
    print('j(E)', j_invariant(A, B))
    print('j(Eprime)', j_invariant(AP, BP))
