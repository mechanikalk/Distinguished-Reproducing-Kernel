"""Numerically evaluate a complex-coordinate grid under the Riemann zeta map.

The display places w = 0.22*zeta(s) in the shared tangent chart; its ambient
plane coordinates are (2 Re w, 2 Im w, 0). This is a chosen function overlay,
not a derivation of zeta from compact-dual geometry.
"""

from pathlib import Path
import json
import re

import mpmath as mp

ROOT = Path(__file__).resolve().parent
mp.mp.dps = 20
SCALE = 0.22
cache = {}


def value(sigma, t):
    sigma, t = round(sigma, 6), round(t, 6)
    key = (sigma, abs(t))
    if abs(complex(sigma - 1, t)) < 0.02:
        return None
    if key not in cache:
        z = complex(mp.zeta(mp.mpc(*key)))
        cache[key] = z
    z = cache[key]
    if t < 0:
        z = z.conjugate()
    # Break curves well outside the displayed square, including at the pole.
    if not (abs(z.real) < 32 and abs(z.imag) < 32):
        return None
    return [round(z.real, 6), round(z.imag, 6)]


def build():
    # Independent known values ensure that the data really use the zeta map.
    assert abs(mp.zeta(2) - mp.pi**2 / 6) < mp.mpf('1e-19')
    assert mp.zeta(0) == -mp.mpf('0.5')
    assert mp.zeta(-2) == 0
    sample = mp.mpc('0.37', '2.15')
    assert abs(mp.zeta(sample.conjugate()) - mp.zeta(sample).conjugate()) < mp.mpf('1e-19')

    real_lines = sorted(set([k / 2 for k in range(-12, 17)]
                            + [k / 8 for k in range(-12, 25)]
                            + [.9375, 1.0625]))
    positive_imag_lines = [.04, .08, .12, .16, .2, .24, .28, .32, .4, .5,
                           .6, .8, 1, 1.2, 1.5, 1.8, 2, 2.5, 3, 3.5,
                           4, 5, 6, 7, 8, 9, 10, 11, 12]
    imag_lines = [-t for t in reversed(positive_imag_lines)] + [0] + positive_imag_lines
    curves = []
    for sigma in real_lines:
        curves.append({'family': 'real', 'value': sigma,
                       'points': simplify(trace(lambda t: value(sigma,t),-480,480))})
    for t in imag_lines:
        curves.append({'family': 'imag', 'value': t,
                       'points': simplify(trace(lambda sigma: value(sigma,t),-240,320))})
    data = {'function': 'Riemann zeta', 'chart_scale': SCALE,
            'domain': {'real': [-6, 8], 'imag': [-12, 12]},
            'precision_decimal_digits': mp.mp.dps,
            'sampling_step': 0.025, 'adaptive_chord_tolerance': 0.001,
            'simplification_tolerance': 0.0015,
            'curves': curves}
    encoded = json.dumps(data, separators=(',', ':'), allow_nan=False)
    (ROOT / 'zeta-plane-data.json').write_text(encoded + '\n')
    source = ROOT / 'compact-dual-common-projection.html'
    fragment = source.read_text()
    fragment, count = re.subn(
        r'(<script type="application/json" data-zeta-plane-data>).*?(</script>)',
        lambda m: m[1] + encoded + m[2], fragment, count=1, flags=re.DOTALL)
    assert count == 1, 'Missing data block in the inline source'
    assert len(fragment.encode()) < 1_000_000, 'Inline fragment exceeds size limit'
    source.write_text(fragment)
    (ROOT / 'riemann-sphere-projection.html').write_text(fragment)
    print(f'Generated {len(curves)} zeta-image curves; {len(cache)} complex evaluations.')
    print(f'Inline source: {len(fragment.encode()):,} bytes. Known-value checks passed.')


def trace(evaluate, lower, upper):
    """Refine visibly curved segments near the pole before simplification."""
    def subdivide(t0,a,t1,b,depth=0):
        if a is None or b is None:
            return [a,b]
        # Entirely off-screen segments need no additional rendering precision.
        if any(min(a[k],b[k])>10 or max(a[k],b[k]) < -10 for k in range(2)):
            return [a,b]
        tm=(t0+t1)/2
        m=evaluate(tm)
        if m is None:
            return [a,None,b]
        dx,dy=b[0]-a[0],b[1]-a[1]
        norm=dx*dx+dy*dy
        fraction=max(0,min(1,((m[0]-a[0])*dx+(m[1]-a[1])*dy)/norm)) if norm else 0
        error=(m[0]-a[0]-fraction*dx)**2+(m[1]-a[1]-fraction*dy)**2
        if depth<9 and (error>0.001**2 or norm>1):
            return subdivide(t0,a,tm,m,depth+1)[:-1]+subdivide(tm,m,t1,b,depth+1)
        return [a,b]

    t0=lower/40
    a=evaluate(t0)
    result=[a]
    for k in range(lower+1,upper+1):
        t1=k/40
        b=evaluate(t1)
        result.extend(subdivide(t0,a,t1,b)[1:])
        t0,a=t1,b
    return result


def simplify(points, tolerance=0.0015):
    """Simplify each finite polyline, retaining explicit pole breaks.

    Error is measured in output-function coordinates, before chart scaling.
    The bound refers to the sampled polyline, not the unsampled analytic curve.
    """
    def reduce_run(run):
        if len(run) < 3:
            return run
        keep = {0, len(run) - 1}
        pending = [(0, len(run) - 1)]
        while pending:
            lo, hi = pending.pop()
            ax, ay = run[lo]
            dx, dy = run[hi][0] - ax, run[hi][1] - ay
            norm = dx * dx + dy * dy
            worst, index = 0.0, None
            for i in range(lo + 1, hi):
                px, py = run[i][0] - ax, run[i][1] - ay
                t = max(0, min(1, (px * dx + py * dy) / norm)) if norm else 0
                error = (px - t * dx) ** 2 + (py - t * dy) ** 2
                if error > worst:
                    worst, index = error, i
            if worst > tolerance * tolerance:
                keep.add(index)
                pending.extend([(lo, index), (index, hi)])
        return [run[i] for i in sorted(keep)]

    result, run = [], []
    for p in points + [None]:
        if p is None:
            if run:
                if result:
                    result.append(None)
                result.extend(reduce_run(run))
                run = []
        else:
            run.append(p)
    return result


if __name__ == '__main__':
    build()
