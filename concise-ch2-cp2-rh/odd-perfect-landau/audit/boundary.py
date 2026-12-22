"""The additional checks on top of the empty-kernel replay."""
import re

from runner import require


def local_header(text, imports, module):
    header = ''.join('import ' + i + '\n' for i in imports)
    require(text.startswith(header + '\nset_option autoImplicit false') and
            re.findall(r'^\s*import\s+([^\n]+)', text, re.M) == imports,
            'Changed imports in ' + module)
    require(not re.search(r'\b(axiom|admit|sorry|sorryAx|opaque|partial|unsafe|classical|Classical|'
                          r'extern|implemented_by|Mathlib|Nat|Lean|Init|Std|propext|Quot|macro|'
                          r'run_cmd|elab|syntax|inductive|structure|instance)\b', text),
            'Unauthorized foundation or command in ' + module)
    require(re.findall(r'^set_option .*', text, re.M) == [
        'set_option autoImplicit false', 'set_option genInjectivity false'],
        'Changed options in ' + module)


def no_new_foundation(data, original, general):
    require(all(n.startswith(('Concise.', 'Contact.')) and
                data[n][1] in {'definition', 'theorem'} for n in general - original),
            'New host dependency or primitive')
    require(all(n.split('.')[0] not in {'Nat', 'OfNat', 'Mul', 'HMul', 'Add', 'HAdd'} and
                not n.startswith('Concise.FieldModel.') and not n.endswith('.DistinctAxis')
                for n in general), 'External arithmetic or axis assumption')


def check_routes(data, ns, closure):
    # Keep construction, necessity and the three identifications separate.
    routes = {
        'internal_return': 'polar_select internal_readings',
        'internal_readings': 'turn_exists divisor_read_exists divisor_read_unique op_special '
                             'op_exchange op_reduced op_completion op_perfect op_diamond_scan '
                             'op_cube_scan op_scans_far op_first_row_return op_first_row_far '
                             'op_first_row_unique op_first_row_split op_first_row_whole '
                             'op_column_exists op_first_diamond op_first_row_faces op_line '
                             'op_divisors op_dual_test op_dual_strict op_dual_landau '
                             'op_ahead_next op_ahead_unique op_ahead_decide op_ahead_landau',
        'divisor_read_unit': 'count_read_start count_read_next cd_self',
        'op_perfect': 'op_scan divisor_prime',
        'op_special': 'op_shape op_exchange',
        'op_exchange': 'op_chain_product op_balance',
        'op_reduced': 'count_gcd count_gcd_unique',
        'op_completion': 'divisor_read_exists op_chain_product',
        'op_scans_far': 'op_diamond_scan op_cube_scan op_prime_cube_far',
        'op_diamond_scan': 'op_row_diamond',
        'op_cube_scan': 'op_row_cube',
        'op_column_exists': 'op_column_return',
        'op_first_row_far': 'op_first_row_test op_far',
        'op_first_row_unique': 'op_first_row_test op_large',
        'op_first_row_split': 'op_first_row_test op_first_row_whole op_five_far',
        'op_first_row_whole': 'op_column_return count_action_cover',
        'op_first_row_faces': 'op_first_row_whole op_face_only',
        'op_first_diamond': 'op_first_row_whole op_via_obstruction',
        'op_first_row_return': 'op_first_row_whole op_column_return',
        'op_dual_test': 'op_compact_mark op_partner_mark op_column_return',
        'op_dual_landau': 'op_dual_test count_image_action',
        'op_ahead_next': 'op_ahead_first',
        'op_ahead_unique': 'op_ahead_min',
        'op_ahead_decide': 'op_ahead_prime op_ahead_witness',
        'op_ahead_landau': 'op_ahead_next op_ahead_decide',
    }
    forbidden = {
        'divisor_read_unit': 'CountInverse CongruentCount UnitResidue CountTotient',
        'divisor_read_exists': 'op_perfect op_special op_completion',
        'op_reduced': 'op_special op_completion',
        'op_column_exists': 'CountPrime OPFirstRow',
        'op_first_row_far': 'op_first_row_return op_first_row_whole op_dual_landau',
        'op_first_row_unique': 'op_first_row_far op_first_row_return',
        'op_dual_test': 'op_dual_landau op_dual_strict',
        'op_ahead_next': 'op_ahead_decide op_ahead_witness op_ahead_landau',
        'op_ahead_unique': 'op_ahead_next op_ahead_decide',
        'op_ahead_decide': 'op_ahead_landau op_first_row_return',
        'op_first_row_return': 'op_dual_landau op_ahead_landau',
    }
    for name in routes.keys() | forbidden.keys():
        scope = closure(data, ns + name)
        for supplier in routes.get(name, '').split():
            require(ns + supplier in scope, f'Missing route {name} to {supplier}')
        for other in forbidden.get(name, '').split():
            require(ns + other not in scope, f'Wrong direction {name} to {other}')
