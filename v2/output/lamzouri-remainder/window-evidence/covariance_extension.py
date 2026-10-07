"""Refined finite covariance evidence using unchanged source arithmetic.

This is floating-point evidence, not an interval positivity certificate.
Run from any directory with Python, NumPy and one BLAS thread.
"""
import hashlib
import json
import math
from pathlib import Path
import sys
import time

import numpy as np

sys.dont_write_bytecode = True
SOURCE = Path('/Users/socrates/projects/physics/fpl/papers/riemann-hypothesis/scripts')
sys.path.insert(0, str(SOURCE))
from faithful_packet_cancellation import PacketArithmetic, product_tail_relative_bound


def run(samples, factors, terms):
    started = time.monotonic()
    model = PacketArithmetic(max_t=13.3, samples=samples, factors=factors,
                             gamma_terms=terms)
    points = np.linspace(0., 13.3, 1331)
    values = np.array([model.covariance(t) for t in points])
    grams = []
    matrices = []
    for count, step in ((27, .5), (54, .25), (41, 13.3/40)):
        lags = np.array([model.covariance(i*step) for i in range(count)])
        matrix = lags[np.abs(np.arange(count)[:, None]-np.arange(count)[None, :])]
        eigenvalues = np.linalg.eigvalsh(matrix)
        matrices.append(matrix)
        grams.append({'dimension': count, 'spacing': step,
                      'max_displacement': (count-1)*step,
                      'min_eigenvalue': float(eigenvalues[0]),
                      'max_eigenvalue': float(eigenvalues[-1]),
                      'condition_number': float(eigenvalues[-1]/eigenvalues[0])})
    comparisons = []
    for t in (.701, .8, 1., 2.):
        direct = float(np.dot(model.gamma_weights, np.cos(model.xi*t)))
        direct += 2*model.half_moment**2*math.cosh(t/2)
        series = model.half_moment**2*math.exp(t/2)
        series -= float(np.dot(model.gamma_moments, np.exp(-model.gamma_rates*t)))
        comparisons.append({'t': t, 'fourier_vs_gamma_series_abs_error': abs(direct-series),
                            'gamma_series_tail_bound_float': model.gamma_series_tail_bound(t)})
    row = {
        'samples': samples, 'product_factors': factors, 'gamma_terms': terms,
        'max_displacement': 13.3,
        'complete_max_norm': math.ceil(math.exp(13.3+.5)),
        'prime_ideal_power_events': len(model.events),
        'covariance_at_zero': float(values[0]),
        'largest_separated_sampled_abs_covariance': float(np.max(np.abs(values[points>.5]))),
        'sampled_max_abs_covariance_t_at_least_13': float(np.max(np.abs(values[points>=13.]))),
        'covariance_at_13_3': float(values[-1]), 'translated_grams': grams,
        'independent_gamma_evaluations': comparisons,
        'product_tail_relative_bound_at_largest_fft_frequency_float':
            float(product_tail_relative_bound(np.pi*samples/4, .25, factors)),
        'roundoff_certified': False, 'unbounded_cancellation_proved': False,
        'arithmetic_zeros_used': False, 'positivity_enforced': False,
        'seconds': time.monotonic()-started,
    }
    return row, values, matrices


if __name__ == '__main__':
    destination = Path(__file__).resolve().parent
    rows = []
    vectors = []
    gram_arrays = []
    for args in ((131072, 32, 160), (262144, 40, 200)):
        row, values, matrices = run(*args)
        rows.append(row)
        vectors.append(values)
        gram_arrays.append(matrices)
        print(json.dumps(row), flush=True)
    result = {'source_sha256': {name: hashlib.sha256((SOURCE/name).read_bytes()).hexdigest()
                              for name in ('faithful_packet_cancellation.py', 'audit_joint_gram.py')},
              'runs': rows,
              'grid_max_absolute_refinement_change': float(np.max(np.abs(vectors[1]-vectors[0]))),
              'gram_refinement_operator_norm_changes':
                  [float(np.linalg.norm(b-a, 2)) for a, b in zip(*gram_arrays)],
              'grid_refinement_interval': [0, 13.3], 'grid_spacing': .01,
              'independent_all_mode_certificate': False}
    (destination/'covariance-extension.json').write_text(json.dumps(result, indent=2)+'\n')
