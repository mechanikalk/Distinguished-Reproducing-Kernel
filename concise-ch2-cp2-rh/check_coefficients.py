"""Numerical illustrations of TWO-FIVE.md, TEN.md and CONTACT.md, independent of the Lean audit.

Use only the Python standard library. The contours, truncation and checks
use double precision without certified error bounds.
"""
import cmath
import math


def swap_origin(point, vector, sign):
    """Reflect a homogeneous vector in the sum of the normalized endpoints."""
    a = 1/math.sqrt(1+sign*sum(abs(x)**2 for x in point))
    normal = (1+a, *(a*x for x in point))
    pairing = vector[0]*normal[0]+sign*sum(x*y.conjugate() for x,y in zip(vector[1:],normal[1:]))
    return tuple(pairing*y/(1+a)-x for x,y in zip(vector,normal))


def motion_scale(source, target, sign):
    """Measure the first coordinate after composing two reflections."""
    middle = swap_origin(source,(1,*source),sign)
    final = swap_origin(target,middle,sign)
    if not final[0] or max(abs(x/final[0]-y) for x,y in zip(final[1:],target)) > 1e-10:
        raise ArithmeticError("composed motion missed the target")
    return abs(final[0])**2


def projector_comparison(left, right):
    """Compute tr(PQ), −tr([P,Q]²) and the squared Hilbert–Schmidt norm."""
    def projector(z):
        d = sum(abs(a)**2 for a in z)
        return [[a*b.conjugate()/d for b in z] for a in z]

    def multiply(a, b):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

    def trace(a):
        return sum(a[i][i] for i in range(3))

    p, q = projector(left), projector(right)
    pq, qp = multiply(p,q), multiply(q,p)
    bracket = [[a-b for a,b in zip(row,col)] for row,col in zip(pq,qp)]
    norm = sum(abs(x)**2 for row in bracket for x in row)
    return trace(pq), -trace(multiply(bracket,bracket)), norm


def mirror_projectors(u, v):
    return projector_comparison((1,u,v),(1,u.conjugate(),v.conjugate()))


def interval_length(n, reference, deleted):
    """Relative broken-line length through the measured coefficient."""
    if n <= 1 or not reference:
        raise ValueError("need a prime norm above one and a nonzero reference")
    radius = 1/math.sqrt(n)
    lo,hi = (1-radius)**2,(1+radius)**2
    return (abs(deleted-lo*reference)+abs(deleted-hi*reference))/((hi-lo)*abs(reference))


def column_ratio(r, b):
    """Directly apply the graph matrix to its defining second column."""
    rb=tuple(sum(x*y for x,y in zip(row,b)) for row in r)
    return sum(abs(x)**2 for x in rb)/sum(abs(x)**2 for x in b)


def split_columns(two, five):
    """Normalize both splits with the same Gaussian representatives."""
    left = (1,two[0]/(1+1j),five[0]/(2+1j))
    right = (1,two[1].conjugate()/(1+1j),five[1].conjugate()/(2+1j))
    return left,right


def split_projectors(two, five):
    """Compare the normalized first roots with the conjugated second roots."""
    left,right = split_columns(two,five)
    h = sum(x*y.conjugate() for x,y in zip(left,right))
    return h, *projector_comparison(left,right)


def oblique_reading(left, right):
    """Read AB*/3 directly, including the squared norm of its skew part."""
    r = [[x*y.conjugate()/3 for y in right] for x in left]
    ids = range(3)
    square = [[sum(r[i][k]*r[k][j] for k in ids) for j in ids] for i in ids]
    residual = max(abs(square[i][j]-r[i][j]) for i in ids for j in ids)
    skew = sum(abs(r[i][j]-r[j][i].conjugate())**2 for i in ids for j in ids)/4
    return r, residual, skew


def response_det(x, y, sign):
    """Solve the two coefficient equations in each coordinate direction."""
    d = 1+sign*sum(a*b.conjugate() for a,b in zip(x,y))
    if d == 0:
        return None
    p = [a/d for a in x]
    columns = []
    for j in (0,1):
        change = sign*y[j].conjugate()
        columns.append([(int(k==j)-change*p[k])/d for k in (0,1)])
    (a,b),(c,f) = columns
    return a*f-b*c


def transverse_trace(radius_squared, sign):
    """Trace the actual connection change with f in the original unit."""
    # The transverse move y -> y+f fixes D. Thus the secant at one
    # unit equals the mixed coefficient, without a small-step limit.
    a = math.sqrt(radius_squared)
    x, f = (a,0), (0,1)

    def connection(y,v):
        def probe(w):
            return sign*sum(p*q for p,q in zip(w,y))
        return tuple((probe(f)*p+probe(v)*q)/(1+probe(x)) for p,q in zip(v,f))

    shifted = (a,1)
    return sum(connection(shifted,v)[j]-connection(x,v)[j]
               for j,v in enumerate(((1,0),f)))


def eta(s, terms=103):
    """Euler transform of the alternating series, with forward differences."""
    row = [(j + 1)**(-s) for j in range(terms)]
    result = 0j
    for k in range(terms):
        result += row[0] * 2.0**(-k-1)
        row = [p - q for p, q in zip(row, row[1:])]
    return result


def zeta(s):
    return eta(s) / (1 - 2**(1-s))


def locate(s):
    # Neither the starting point nor the iteration is restricted to the line.
    h = 0.0001
    for _ in range(5):
        s -= eta(s) * (2*h) / (eta(s+h) - eta(s-h))
    if abs(zeta(s)) > 1e-10:
        raise ArithmeticError("large residual at the candidate zero")
    return s


def quarter_determinants(s):
    """The same unshifted Gram matrix, using two distinct shift rules."""
    z = (2*s-1)**2
    d, h = math.sqrt(2), math.sqrt(5)
    mixed = abs(d+1j*h)**2
    shared = (3+z)*(6+z)-mixed
    at_two, at_five = (n**s+n**(1-s) for n in (2,5))
    return shared, at_two*at_five-mixed


def sample(name, f, rho, order, radius=0.05, size=48):
    """Extract coefficients from nearby values by discrete Cauchy integration."""
    rotations = [cmath.exp(2j*math.pi*k/size) for k in range(size)]
    samples = {key: [] for key in (1, 2, 5, 'B', 'C', 'D', 'j', 'other', 'other2', 'other5', 'pair2', 'pair5')}
    for w in rotations:
        s = rho + radius*w
        value = f(s)*f(1-s)
        samples[1].append(value)
        # A second contour about 1-conjugate(rho). Its leading coefficient
        # need not equal that of the first contour, so normalize separately.
        t = 1-rho.conjugate()+radius*w
        other = f(t)*f(1-t)
        samples['other'].append(other)
        samples['other2'].append(other*(1-2**(-t)))
        samples['other5'].append(other*(1-5**(-t)))
        # Keep the reflected side fixed. This independently measures the
        # single and double deletions and the common multiples.
        samples['B'].append(value * (1-2**(-s)))
        samples['C'].append(value * (1-5**(-s)))
        samples['D'].append(value * (1-2**(-s)) * (1-5**(-s)))
        samples['j'].append(value * 10**(-s))
        for n in (2, 5):
            samples[n].append(value * (1-n**(-s)) * (1-n**(s-1)))
            samples['pair'+str(n)].append(other * (1-n**(-t)) * (1-n**(t-1)))

    def coefficient(n, k):
        return sum(p*w**(-k) for p, w in zip(samples[n], rotations)) / (size*radius**k)

    X = coefficient(1, order)
    Yother = coefficient('other', order)
    if min(abs(X), abs(Yother)) < 1e-5 or any(abs(coefficient(n, j)) > 1e-7
                           for j in range(order) for n in samples):
        raise ArithmeticError("sampled coefficients inconsistent with supplied order")
    # Use all three measured coefficients, with no choice of a phase.
    point = (X, coefficient(2, order), coefficient(5, order))
    reflected = (Yother, coefficient('pair2', order), coefficient('pair5', order))
    for b, c in zip(point, reflected):
        if abs((b/X).conjugate()-c/Yother) > 1e-7:
            raise ArithmeticError("paired reflection gave a different ray")
    d = sum(abs(a)**2 for a in point)
    minors = sum(abs(point[i]*point[j].conjugate()-point[j]*point[i].conjugate())**2
                 for i,j in ((0,1),(1,2),(2,0)))
    quadrance = minors/d**2
    pair = abs(X)**2/d
    triangle = X.conjugate()**2 * sum(a*a for a in point)/d**2
    ratio = triangle/pair
    # Use the separately measured reflected point to check the orientation.
    via_other = (X.conjugate()*sum(a*b.conjugate() for a,b in zip(point,reflected))
                 * Yother / (d*sum(abs(a)**2 for a in reflected)))
    defects = [(n**rho+n**(1-rho)-n-1)/n for n in (2,5)]
    scale = 1+sum(abs(v)**2 for v in defects)
    deficit = 2*sum(v.imag**2 for v in defects)/scale
    if max(abs(triangle-via_other), abs(quadrance-(1-abs(ratio)**2)),
           abs(ratio-(1+sum(v*v for v in defects))/scale),
           abs(1-ratio.real-deficit)) > 1e-7:
        raise ArithmeticError("oriented insertion or sum of squares failed")
    u,v = point[1]/X,point[2]/X
    base = 1+abs(u)**2+abs(v)**2
    overlap, minus_trace, bracket_norm = mirror_projectors(u,v)
    if max(abs(overlap-(1-quadrance)),abs(minus_trace-bracket_norm),
           abs(bracket_norm-2*overlap*(1-overlap))) > 1e-10:
        raise ArithmeticError("mirror projector and commutator traces disagree")
    if 0 < rho.real < 1 and overlap.real <= 9/49:
        raise ArithmeticError("mirror projector overlap below the strip bound")
    if (bracket_norm < 1e-14) != (abs(2*rho.real-1) < 1e-9):
        raise ArithmeticError("unexpected mirror commutator for the sampled points")
    mixed_entry = (1+u*u+v*v)**3
    label_ratio = mixed_entry/base**3
    if max(abs(label_ratio-ratio**3),abs(abs(label_ratio)**2-(1-quadrance)**3),
           abs((1-label_ratio.real)*2-abs(1-label_ratio)**2
               -quadrance*(1+(1-quadrance)+(1-quadrance)**2))) > 1e-7:
        raise ArithmeticError("raw compact table comparison failed")
    # Measure all four cells from two contours, before imposing equal
    # diagonals. Check the real gap and the determinant in the same units.
    p = tuple(a/X for a in point)
    y = tuple(a/Yother for a in reflected)

    def compact(left, right):
        return sum(a*b.conjugate() for a,b in zip(left, right))**3

    ii, ij, ji, jj = (compact(a, b) for a, b in ((p,p), (p,y), (y,p), (y,y)))
    # Keep the second contour independent. At a mixed pole a forward
    # determinant would be missing, never an extra zero solution.
    j0 = response_det(p[1:],p[1:],1)
    j1 = response_det(p[1:],y[1:],1)
    if j0 is None or j1 is None or max(abs(j0*ii-1),abs(j1*ij-1),
                                      abs(j0/j1-label_ratio)) > 1e-7:
        raise ArithmeticError("unexpected response at the sampled coefficient pair")
    loss = (ii+jj-ij-ji)/ii
    determinant = (ii*jj-ij*ji)/ii**2
    if max(abs(jj/ii-1), abs(ij/ii-label_ratio), abs(ji/ii-label_ratio.conjugate()),
           abs(loss-2*(1-label_ratio.real)), abs(loss-determinant-abs(1-ij/ii)**2),
           abs(determinant-(1-(1-quadrance)**3))) > 1e-7:
        raise ArithmeticError("the two contours disagree on the compact bound")
    if (loss.real < 1e-10) != (abs(2*rho.real-1) < 1e-9):
        raise ArithmeticError("unexpected compact loss for the sampled points")
    direct = 1-abs(sum(a*a for a in point))**2/d**2
    contour = 1-abs(sum(a*b.conjugate() for a,b in zip(point,reflected)))**2 / (
        d*sum(abs(a)**2 for a in reflected))
    if max(abs(quadrance-direct),abs(quadrance-contour)) > 1e-7:
        raise ArithmeticError("independent mirror quadrances disagree")
    if (quadrance < 1e-14) != (abs(2*rho.real-1) < 1e-9):
        raise ArithmeticError("unexpected mirror quadrance for the sampled points")
    readings = {}
    lengths = {}
    minima = {}
    roots = {}
    for n in (2, 5):
        Y = coefficient(n, order)
        lengths[n] = interval_length(n,X,Y)
        if abs(lengths[n]-math.cosh((rho.real-0.5)*math.log(n))) > 1e-7:
            raise ArithmeticError("the two endpoint distances do not recover the exponent")
        B = (n+1)*X - n*Y
        readings[n] = (abs(B)**2 + abs(B**2 - 4*n*X**2)) / (2*n*abs(X)**2)
        expected = n**(2*rho.real-1) + n**(1-2*rho.real)
        if abs(readings[n]-expected) > 1e-7:
            raise ArithmeticError("coefficient comparison failed")
        # Recover the unordered roots from the measured coefficients.
        # In compact homogeneous coordinates P=(1,-1,0), Z=(c,c,w).
        trace = B/X
        delta = cmath.sqrt(trace**2 - 4*n)
        roots[n] = sorted(((trace+delta)/2,(trace-delta)/2),key=abs)
        for u,v in (roots[n],roots[n][::-1]):
            mass = abs(u)**2 + abs(v)**2
            minimum = abs(v-u.conjugate())**2 / (2*mass)
            if abs((1-2*minimum)*readings[n]-2) > 1e-7:
                raise ArithmeticError("inconsistent polar normalization")
            for c, w in ((1, 0), (0, 1), (1+2j, 3-1j)):
                zz = 2*abs(c)**2 + abs(w)**2
                quad = 1 - abs((v+u.conjugate())*c.conjugate())**2 / (mass*zz)
                remainder = abs(v+u.conjugate())**2 * abs(w)**2 / (2*mass*zz)
                if abs(quad-minimum-remainder) > 1e-7:
                    raise ArithmeticError("compact projection gap failed")
            if n in minima and abs(minima[n]-minimum) > 1e-7:
                raise ArithmeticError("minimum depends on the order of the roots")
            minima[n] = minimum
    # Sorting by modulus aligns the two root pairs up to a global reversal.
    # Reversing just one pair changes the overlap but preserves its unit locus.
    split_norms = {}
    split_denominators = {}
    probes = []
    exponent = 2*rho.real-1
    for i in (1,-1):
        for k in (1,-1):
            h, eta, minus, norm = split_projectors(roots[2][::i],roots[5][::k])
            left,right = split_columns(roots[2][::i],roots[5][::k])
            r, residual, skew = oblique_reading(left,right)
            probes.append(column_ratio(r,right))
            if max(residual,abs(eta*(1+2*skew)-1),abs(eta*probes[-1]-1)) > 1e-7:
                raise ArithmeticError("reciprocal idempotent or skew norm failed")
            a,b = 2**(i*exponent),5**(k*exponent)
            expected = 9/((1+a+b)*(1+1/a+1/b))
            if max(abs(h-3),abs(eta-expected),abs(minus-norm),
                   abs(norm-2*eta*(1-eta))) > 1e-7:
                raise ArithmeticError("split projector comparison failed")
            if (norm < 1e-14) != (abs(exponent) < 1e-9):
                raise ArithmeticError("unexpected split commutator for the sampled points")
            split_norms[i*k] = norm
            split_denominators[i*k] = 9/eta
    average = (1+8*(lengths[2]*lengths[5])**2)/9
    if abs(sum(probes)/len(probes)-average) > 1e-7:
        raise ArithmeticError("the two coefficient intervals and the average norm ratio disagree")
    # Measure both denominator values without choosing either local root.
    mean = 3+readings[2]+readings[5]+readings[2]*readings[5]/2
    halfgap = math.sqrt(max(0,readings[2]**2-4)*max(0,readings[5]**2-4))/2
    if max(abs(split_denominators[sign]-(mean-sign*halfgap)) for sign in (1,-1)) > 1e-7:
        raise ArithmeticError("unordered coefficient and projector comparisons disagree")
    B, C, D, common = (coefficient(k, order) for k in ('B', 'C', 'D', 'j'))
    j = X-B-C+D
    if abs(j-common) > 1e-7*abs(X) or abs(X*D-B*C) > 1e-7*abs(X)**2:
        raise ArithmeticError("inclusion-exclusion or factorization failed")
    m2, m5 = (1+1j)*(X-B)/X, (2+1j)*(X-C)/X
    m10 = (1+1j)*(2+1j)*j/X
    if abs(m10-m2*m5) > 1e-7:
        raise ArithmeticError("multiplier product failed")

    def read(m):
        return abs(m)**2 + 1/abs(m)**2

    readings[10] = read(m10)
    mixed = []
    signed = []
    other = []
    for n, p, a in ((2, 1+1j, m2), (5, 2+1j, m5)):
        b = p*(1-coefficient('other'+str(n), order)/Yother)
        other.append(b)
        mixed.append(abs(a*b.conjugate()-1))
        signed.append(abs(a)**2-1)
        if abs(signed[-1]-(n**(1-2*rho.real)-1)) > 1e-7:
            raise ArithmeticError("simultaneous contact defect failed")
        if abs(signed[-1]**2/(1+signed[-1])-(readings[n]-2)) > 1e-7:
            raise ArithmeticError("reciprocal reading mismatch")
    mixed.append(abs(m10*(other[0]*other[1]).conjugate()-1))
    if max(mixed) > 1e-7:
        raise ArithmeticError("mixed contact failed at the reflected point")
    if (max(map(abs, signed)) < 1e-7) != (abs(2*rho.real-1) < 1e-9):
        raise ArithmeticError("unexpected simultaneous contact result")
    cross = read(m2/m5)
    if max(abs(read(m2)-readings[2]), abs(read(m5)-readings[5]),
           abs(readings[2]*readings[5]-readings[10]-cross)) > 1e-7:
        raise ArithmeticError("paired and one-sided readings disagree")
    shared = 3+readings[2]+readings[5]
    if max(abs(split_denominators[1]-shared-cross),
           abs(split_denominators[-1]-shared-readings[10])) > 1e-7:
        raise ArithmeticError("two relative root orders disagree with the product or quotient")
    gap = readings[5] - readings[2]
    if abs(gap-readings[2]*readings[5]*(minima[5]-minima[2])) > 1e-7:
        raise ArithmeticError("polar minimum comparison failed")
    # The radii come from the measured paired coefficients. Independently
    # read the two polar minima computed from both root orderings.
    r, u = (1/readings[n] for n in (2,5))
    K2, K5 = (1+r)**3, (1+u)**3
    L2, L5 = (1-r)**(-3), (1-u)**(-3)
    # Different directions have the same radial formulas. Compute each
    # forward response from its columns, before checking those formulas.
    x2 = (math.sqrt(r),0)
    x5 = (1j*math.sqrt(u/2),math.sqrt(u/2))
    jp2,jp5,jm2,jm5 = (response_det(x,x,s).real for s in (1,-1) for x in (x2,x5))
    plus_gap, minus_gap = jp5/jp2-1, jm2/jm5-1
    if max(abs(jp2*K2-1),abs(jp5*K5-1),abs(jm2/L2-1),abs(jm5/L5-1)) > 1e-7:
        raise ArithmeticError("marker columns disagree with the tables")
    distance = math.log(10)*math.log(2.5)*(rho.real-0.5)**2
    if 0 < rho.real < 1 and min(plus_gap-8*distance/13,minus_gap-20*distance/13) < -1e-7:
        raise ArithmeticError("one-face response gap below the strip bound")
    p,m = (motion_scale(x2,x5,sign) for sign in (1,-1))
    if max(abs(p*(1+u)-(1+r)),abs(m*(1-u)-(1-r)),
           abs((p-m)*(1-u*u)-2*(minima[5]-minima[2]))) > 1e-7:
        raise ArithmeticError("chart scales disagree with the two minima")
    if 0 < rho.real < 1 and not (1872/1085*(rho.real-0.5)**2-1e-7 <= p-m <= 8*distance/3+1e-7):
        raise ArithmeticError("chart scale gap outside the strip bounds")
    # Put the two measured radii on the same axis for the Ricci comparison.
    # The mixed-direction points used for the determinant test need not
    # share any transverse vector.
    trace_gaps = []
    for sign, bound in ((1,324/217),(-1,36/7)):
        t2, t5 = (transverse_trace(rad,sign) for rad in (r,u))
        diff = t5-t2
        if max(abs(t2*(1+sign*r)-3*sign),abs(t5*(1+sign*u)-3*sign),
               abs(diff*(1+sign*r)*(1+sign*u)-3*(minima[5]-minima[2]))) > 1e-7:
            raise ArithmeticError("transverse trace or gap failed")
        if 0 < rho.real < 1 and not (bound*(rho.real-0.5)**2-1e-7 <= diff
                                      <= 12*distance/(2+sign)**2+1e-7):
            raise ArithmeticError("transverse trace gap outside the strip bounds")
        trace_gaps.append(diff)
    orbit_gap = (K5*L2-K2*L5)/(L2*L5)
    a,b = 1-r*r, 1-u*u
    via_minima = (minima[5]-minima[2])*(r+u)*(a*a+a*b+b*b)
    if max(abs(orbit_gap-via_minima), abs(r+minima[2]-0.5),
           abs(u+minima[5]-0.5)) > 1e-7:
        raise ArithmeticError("two-face marker comparison failed")
    lower = 27/104*math.log(10)*math.log(2.5)*(rho.real-0.5)**2
    if 0 < rho.real < 1 and orbit_gap < lower-1e-7:
        raise ArithmeticError("marker comparison below the strip bound")
    if orbit_gap < -1e-7 or (abs(orbit_gap)<1e-7) != (abs(2*rho.real-1)<1e-9):
        raise ArithmeticError("unexpected marker orbit for the sampled point")
    print(f"{name:20s}  {rho:.9f}  {order:2d}  "
          f"{readings[2]:.9f}  {readings[5]:.9f}  {readings[10]:.9f}  {cross:.9f}  {gap:.9f}")
    print(f"    mixed error at 2,5,10 <= {max(mixed):.3g}    "
          f"signed defects at 2,5 = {signed[0]:+.9f}, {signed[1]:+.9f}")
    print(f"    polar minima at 2,5 = {minima[2]:.9f}, {minima[5]:.9f}")
    print(f"    squared radii = {r:.9f}, {u:.9f}    K5/L5 - K2/L2 = {orbit_gap:.10g}")
    print(f"    compact quadrance to the mirror = {quadrance:.10g}    "
          f"reflection contour discrepancy = {abs(quadrance-contour):.3g}")
    print(f"    relative lengths at 2 and 5 = {lengths[2]:.10g}, {lengths[5]:.10g}    "
          f"mean squared norm ratio = {average:.10g}")
    print(f"    projector overlap = {overlap.real:.10g}    squared commutator norm = {bracket_norm:.10g}")
    print(f"    split projector squared commutator norms (aligned, one swap) = "
          f"{split_norms[1]:.10g}, {split_norms[-1]:.10g}")
    print(f"    |1 - triangle/pair| = {abs(1-ratio):.10g}    "
          f"real deficit = {deficit:.10g}")
    print(f"    |1 - mixed label/diagonal| = {abs(1-label_ratio):.10g}    "
          f"real label deficit = {1-label_ratio.real:.10g}")
    print(f"    normalized four-cell loss = {loss.real:.10g}    "
          f"normalized determinant = {determinant.real:.10g}")
    print(f"    one-face gaps = {plus_gap:.10g}, {minus_gap:.10g}    "
          f"mixed response mismatch = {abs(j0/j1-1):.10g}")
    print(f"    squared motion scales (+, -) = {p:.10g}, {m:.10g}    gap = {p-m:.10g}")
    print(f"    transverse trace gaps (+, -) = {trace_gaps[0]:.10g}, {trace_gaps[1]:.10g}")
    return gap


def changed_factor(s):
    return (1 - 2*3**(-s))*zeta(s)


def multiplier(s):
    return (1+3*27**(-s))*(1+9*27**(-s))


def positive_factor(s):
    return multiplier(s)*zeta(s)


def main():
    if response_det((1j,0),(-1j,0),1) is not None:
        raise ArithmeticError("the mixed pole has a spurious forward response")
    print("Readings at 2, 5, the product and the quotient. Gap = R5 - R2.")
    print("Function              Candidate zero             Order       R2           R5          R10         Cross         Gap")
    rho = locate(0.46+14.1j)
    sample("zeta", zeta, rho, 2)
    shared, local = quarter_determinants(rho)
    print(f"  quarter-turn determinants at this sample, shared {shared:.10g}, local {local:.10g}")
    # Hold the two multipliers fixed and double the order of the base only.
    sample("squared base", lambda s: zeta(s)**2, rho, 4, 0.08)
    s = (math.log(2) + 2j*math.pi) / math.log(3)
    gap = sample("modified at 3", changed_factor, s, 1)
    reflected = sample("reflected", changed_factor, 1-s, 1, 0.03)
    if gap <= 0 or abs(gap-reflected) > 1e-7:
        raise ArithmeticError("off-line check failed")
    rho2 = 1/3 + 1j*math.pi/math.log(27)
    for s in (rho2, 0.2+1.4j, 0.72-2j):
        if abs(27**(s-0.5)*multiplier(s)-27**(0.5-s)*multiplier(1-s)) > 1e-10:
            raise ArithmeticError("the modified completion lost reflection")
    positive_gap = sample("positive at 3", positive_factor, rho2, 2, 0.03)
    if positive_gap <= 0:
        raise ArithmeticError("positive-coefficient check failed")


if __name__ == "__main__":
    main()
