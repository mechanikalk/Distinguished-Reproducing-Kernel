"""Join the historical indexes to the finite replay without transferring proof status."""
import argparse
import csv
import gzip
import hashlib
import io
import json
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
HISTORY = '1aef73aab47bda71feb7458baece979404d6501028500ba556e1641571e1e3b7'


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def table(text):
    return list(csv.DictReader(io.StringIO(text), delimiter='\t'))


def output(rows):
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(rows[0]), delimiter='\t', lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue()


def keyed(rows, key):
    values = {r[key]: r for r in rows}
    check(len(values) == len(rows), 'ambiguous '+key)
    return values


def history(path=None):
    raw = gzip.decompress((HERE / 'source-index.json.gz').read_bytes())
    check(digest(raw) == HISTORY, 'changed historical inventory')
    files = json.loads(raw)
    earlier = json.loads(files['source-coverage.json'])
    if path:
        old = path / 'verification/work-intrinsic-return-row-search/paths'
        for name, text in files.items():
            check((old / name).read_text() == text, 'different earlier report '+name)
        for name, sha in earlier['inputs_sha256'].items():
            check(digest((path / name).read_bytes()) == sha, 'changed earlier input '+name)
    statements = gzip.decompress((HERE / 'source-statements.tsv.gz').read_bytes())
    src = 'verification/work-intrinsic-return-row-orbit/historical.tsv'
    check(digest(statements) == earlier['inputs_sha256'][src], 'changed historical statements')
    reports = {k[:-4]: table(t) for k,t in files.items() if k.endswith('.tsv')}
    reports['source-statements'] = table(statements.decode())
    return reports


def current(directory):
    totals = json.loads((directory / 'totals.json').read_bytes())
    raw = gzip.decompress((directory / 'kernel.json.gz').read_bytes())
    check(digest(raw) == totals['ledger_sha256'], 'changed proof inventory')
    for name, sha in totals['files'].items():
        check(digest((ROOT / name).read_bytes()) == sha, 'different current source '+name)
    rows, proofs, _, _, count, book = json.loads(raw)
    kinds = {n:k for n,k,*_ in rows}
    proof_args = {n:a for n,a,_ in proofs}
    check(len(kinds) == len(rows) == totals['replayed'], 'duplicate or missing declaration')
    check(len(proof_args) == count == totals['recorded_theorems'], 'missing theorem')
    check(set(proof_args) == {n for n,k in kinds.items() if k=='theorem'}, 'theorem type mismatch')
    check([n for n,_ in book[5][0]] == list(proof_args), 'projection coverage')
    # Check the internal uses of the zero tests against actual proof dependencies.
    joint, = [n.removesuffix('RH.incidence_minor') for n in proof_args
              if n.endswith('.Joint.RH.incidence_minor')]
    edges = {r[0]:set(r[3]) for r in rows}
    for caller, target in [('RH.join_pole','hp_zero'), ('RH.incidence_minor','hs_incident'),
                           ('hs_incident','hs_div_zero')]:
        check(joint+target in edges[joint+caller], 'missing zero test in '+caller)
    applied = dict(book[2])
    check(len(applied)==len(book[2]) and applied.keys() <= proof_args.keys(), 'unknown application')
    counts = Counter(used for _,_,_,_,used in premise_uses(proof_args,applied))
    check(counts[True]==totals['supplied_propositions'] and
          counts[False]==totals['remaining_proposition_binders'], 'binder inventory mismatch')
    return kinds, proof_args, applied, totals['ledger_sha256']


# Human comparisons on the recovered carrier. Check every cited theorem and
# its actual specialization. A source key alone never certifies equivalence.
# Several later displays repeat the same automorphy equations. Keep their
# source keys distinct, but audit the same theorem and domain at every use.
LIFT_COMPARISONS = (
    ('2','hs_same_group','','the two returned tables have the same comparison actions and isometries'),
    ('2 316','unit_lift','act','a table action lifts with the scalar row unchanged to a total and onto relation preserving both forms'),
    ('2','full_fixes_origin','law all full','a total signed isometry with an affine image at every affine input fixes the origin projectively'),
    ('2','fixed_phase','law all hit','a lift fixing the projective origin has one common unit factor on the whole affine chart'),
    ('2','fixed_carrier','law hit unit ra au','the same unit factor acts on the scalar coordinate of every aligned lift including those at infinity'),
    ('2 539 669','dual_stabilizer','law all','among total homogeneous isometries of either form the origin stabilizer is exactly the intersection preserving both forms'),
    ('2','chart_action_iff','law all','full affine domain, fixed projective origin and a common unit factor each characterize an action on both tables'),
    ('2 539 669','lift_table_iff','','for each sign the affine relations induced by origin stabilizers are exactly the compact table actions'),
    ('2','signed_orbit','','every pair of compact chart points is connected by a signed motion and the orbit of a ball point on the negative face is exactly the ball'),
    ('2','origin_test','','on either table a chart image of the origin with the original raw diagonal exists exactly when the origin is a chart image of itself'),
    ('2','origin_unit','law all','a signed isometry fixes the projective origin exactly when it admits a factor of unit norm there'),
    ('42 314 446 508','lift_first','s','the leading coordinate of a rescaled unit lift represents the scale factor'),
    ('42 314','lift_single','law all one two','for one homogeneous isometry the affine output and its factor are unique on rows'),
    ('42','lift_iff','law all h','an affine output exists exactly when the homogeneous image has nonzero first coordinate'),
    ('42','moving_swap','base pd','a reflection sends the origin to any affine point of positive diagonal with a positive factor'),
    ('42','moving_pole','law all h nx','moving the origin to another affine row forces a missing affine input with zero leading coordinate in its image'),
    ('42','ball_lift_total','law all bx','a total negative-form isometry has an affine output at every ball point'),
    ('42','ball_lift_iff','law hit','a defined negative chart step preserves ball membership in both directions'),
    ('43','lift_chain','law all other full','composing the two total homogeneous relations preserves the same signed form'),
    ('43 508','lift_cocycle_iff','law all other full first second','given both affine steps the factors of the composite are precisely their product'),
    ('43','gram_factor','h one three jk ik','rescaling two representatives multiplies the form value by the first factor times the adjoint of the second'),
    ('43 447 509','chart_entry','law one two','the original signed affine entry is the image entry times the left factor and the adjoint of the right factor'),
    ('43','lift_diagonal','law hit xx yy ni','the image diagonal times the squared modulus of its endpoint factor equals the original diagonal'),
    ('43','automorphy_laws','','the recovered frame gives both signed chart laws for the same returned pair'),
    ('44','preserved_read','law au bv','transporting the two lifts preserves the signed pair reading and quadrance'),
    ('44 612 666 691','automorphy_read','law au bv ni nj one two','independent nonzero rescalings of the images preserve the exact pair modulus and quadrance graph'),
    ('44','automorphy_domain','law au bv ni nj one two','a reading exists before transport exactly when one exists after rescaling the images'),
    ('45 511','endpoint_phase','ri ni','a nonzero aligned factor decomposes into a positive magnitude and a unique unit phase'),
    ('45','compact_cubic','h','the compact weight laws give cubed endpoint factors for the table and cubed phases for normalized entries'),
    ('45','partner_cubic',"bx by' bu bv h",'the reciprocal weight laws give the reverse transport formula for the partner table and its normalization in the ball'),
    ('45 46 315 500 510 511 612 691','chart_compact','law one two','endpoint powers and phases recover the original compact entries from their images at every weight including the returned cube'),
    ('45 46 315 500 510 511 612 691','chart_partner',"law one two bx by'",'on ball inputs endpoint powers and phases recover the image entries from the originals at every reciprocal weight including the returned partner'),
    ('46','inverse_entry','law one two','a genuine reciprocal at the input transports to a genuine reciprocal at the image in the reverse direction to the form'),
    ('46','weight_covariance','move ik jk','the two endpoint powers carry raw entries at the corresponding weight'),
    ('46 500','weight_amplitude_covariance','atx aty move pi pj ik jk pk qk','normalization of a weighted entry retains the powers of the two endpoint phases'),
    ('46','endpoint_weights','ri ni rj nj atx aty move','transport of the mixed and two diagonal entries yields raw and normalized transport at every internal count'),
    ('47','automorphy_compact','path scale agree ck','compact normalized products around a closed word agree at each weight under independent rescaling of the transported lifts'),
    ('47','automorphy_partner',"path scale agree ball ball' ck",'normalized products of reciprocal powers around a closed word agree when both affine families are in the ball'),
    ('47','chart_plus_word','law path move ck','compact chart transport preserves each normalized product around a closed word at every internal weight'),
    ('47','chart_minus_word','law path move ball ck','negative chart transport preserves each normalized reciprocal product around a closed word at every weight from ball inputs'),
    ('48','word_over','path onto pa pb','a word lifts along a surjection with prescribed endpoint names and equivalent evaluations'),
    ('48','chart_word','path move','a closed word lifts to names carrying the homogeneous images without a global selection of representatives'),
    ('48','automorphy_cycle','path scale agree','a closed signed product retains its value and the domain requiring nonzero visited diagonals and edges'),
    ('48 612 666 691','chart_cycle','law path move','the same signed cycle graph holds before and after affine transport at every vertex'),
    ('48','automorphy_gram','rb scale agree','a four-point ratio retains its graph including zeros of the numerator under transported lift changes'),
    ('48 612 621 666 691','chart_cross','law one two three four','four chart images suffice to preserve the entire signed cross-ratio graph'),
    ('48 666 691','chart_kernel_word','path move','each signed chart law preserves normalized closed products for the corresponding returned table with ball inputs on the negative face'),
    ('48','automorphy_normalized','path ra rb pa pb scale agree','the two products of normalized form entries have one common value on positive diagonals even with mixed zeros'),
    ('63 616','automorphy_substitution','law au bv ni nj one two','evaluation by any given relation on quadrance has the same graph after transport and independent lift changes'),
    ('316','turn_build','s','the return on a carried frame is an action on both tables'),
    ('615','hs_laws','h','the signed quadrance used for substitution adds to the pair modulus to give the unit'),
)

# Keep the graph allowing zero mixed entries separate from its restriction
# to nonzero cycles. Each key retains the domain of its cited declaration.
GRAM_COMPARISONS = (
    ('73 80 507','gram_ratio_pair','h g xy','multiplying opposite outgoing ratios gives the pair modulus even when the mixed entry vanishes'),
    ('73 80 505 507','gram_loop_cycle','','the ordered triangle on the nonzero cycle domain is exactly the nonzero part of the outgoing triple product'),
    ('73 233','gram_loop_adjoint','h g','reversing the three outgoing edges takes the adjoint of the product'),
    ('74','gram_normalized_at','first second third uv iw det','the normalized determinant exists at the proposed value exactly when the diagonal product is nonzero and multiplying by it gives the raw determinant'),
    ('75','gram_triangle_total','ra rb rc na nb nc','three represented nonisotropic lifts give all three pair moduli, the ordered product and the normalized determinant together'),
    ('75 235 577','gram_triangle_identity','h','the normalized determinant plus the three pair moduli equals one plus the ordered product and its adjoint'),
    ('76','gram_triangle_compare',"first second pa pb pc rs rs' rk rk'",'with matched pair moduli the determinants agree on rows exactly when the two sums of each loop with its adjoint agree'),
    ('76 617','phase_witness','','two compact affine triples have the same pair moduli and distinct opposite nonzero self-adjoint loop values'),
    ('76 617','phase_example','','two compact affine triples agree on all pair moduli and differ in both normalized determinant and sum of the loop with its adjoint'),
    ('78','gram_loop_gauge','ia jb kc ni nj nk','independent nonzero changes of the three lifts preserve the entire outgoing loop value including zero'),
    ('79 88 506','projection_cycle','ra na path','on aligned nonisotropic families a signed cycle reading is exactly a nonzero trace of the ordered projector product'),
    ('81','outgoing_gauge','path change','the closed product of outgoing ratios is unchanged by independent nonzero changes of lifts even with zero mixed entries'),
    ('85 451 516','projector_at','zz az','the output is a multiple of the line representative with coefficient given by the mixed entry divided by the nonzero diagonal'),
    ('85','projector_drop','zz nd ra','the projector gives the component removed by the signed perpendicular drop'),
    ('85','projector_total','zz nd ra','a nonzero diagonal gives a projector output at every aligned input'),
    ('85','projector_single','one two','any two projector outputs on the same input agree in both coordinates on rows'),
    ('85 516','centered_total','zz nd rj','subtracting any aligned scalar times the identity from the projector gives a total relation on the carrier'),
    ('85','center_laws','','a single self-adjoint inverse of three centers every nonisotropic projector on either signed carrier'),
    ('86 516','center_unique','ee ae','the sum of three units has a unique multiplicative inverse and that inverse is self-adjoint'),
    ('86','projector_descent','iz ni','nonzero rescaling of the line representative leaves the projector graph unchanged'),
    ('86','centered_descent','kz nk','nonzero rescaling of the line representative preserves the centered graph'),
    ('86','turned_descent','kz nk','nonzero rescaling of the line representative preserves the scalar multiple of the centered graph'),
    ('86','projector_fixed','zz nd','the fixed vectors are exactly the scalar multiples of the nonisotropic representative'),
    ('86','projector_idempotent','one','every projector output is fixed by the same projector'),
    ('86','projector_trace','zz nd','the projector trace exists and equals one'),
    ('86','center_test','zz nd rj ee ae','subtracting an aligned scalar times the identity gives zero trace exactly when three times the scalar is one'),
    ('86','centered_trace','zz nd ee ae jb','centering by the inverse of three gives precisely the zero trace'),
    ('86','turned_trace','zz nd ee ae jb ri','every aligned scalar multiple of the projector centered by one third has precisely the zero trace'),
    ('86','projector_adjoint','one two','moving the projector across the signed form preserves every mixed reading'),
    ('86','centered_adjoint','fixed one two','the centered operator is self-adjoint for every self-adjoint centering scalar'),
    ('86','turned_skew','fixed one two bc ae','after the scalar quarter-turn the two mixed readings for the centered operator add to zero'),
    ('87 517','projector_pair_trace','pair','the trace of the two projectors in succession is exactly the pair modulus'),
    ('87 453 517','centered_pair_trace','ee ae jb pair','the centered product has trace t exactly when one third plus t is the pair modulus'),
    ('88','word_projection','path','every nonempty edge word admits the ordered product of projectors at its outgoing vertices'),
    ('88 452 518 619','projection_trace','ra na path','the trace of a closed projector word is exactly the product of outgoing ratios including zero on aligned nonisotropic families'),
    ('88 619','projector_loop_trace','h','the trace on three successive projectors is the ordered triangle product'),
    ('81 88','projection_product_gauge','change path','independent nonzero changes of lifts preserve the composite projector graph and its trace on any given word'),
    ('89','bracket_trace_total','aa na bb nb','the square of the projector commutator has a trace for nonisotropic representatives'),
    ('89','bracket_reading','read','a signed pair reading gives a commutator spread that is unique on rows'),
    ('90','projector_four','ab ba xy aa','repeating a pair gives trace equal to the squared modulus reading and following a pair by its reverse gives the modulus reading'),
    ('90','commutator_square','pair sq tr','the commutator square trace plus twice the pair modulus equals twice the square of that modulus'),
    ('90 454 519','bracket_spread','read','the spread defined by the signed negative half trace equals the signed product of the pair modulus and its complementary quadrance'),
    ('94','projector_covariance','law all zu av bw','a total signed isometry preserves and reflects the projector graph on related representatives, inputs and outputs'),
    ('94','centered_covariance','law all zu av bw','a total signed isometry preserves and reflects the centered projector graph on the three related lifts'),
    ('94','turned_covariance','law all zu av bw','the same covariance holds after scalar multiplication of the centered projector'),
    ('233 240','gram_unit_matrix','pa pb pc','positive diagonals give unit representatives whose six outgoing ratios are exactly the normalized form amplitudes'),
    ('233','gram_pair_product','h g one','opposite outgoing ratios multiply to the corresponding pair reading'),
    ('234 480 575','centered_cubic','det xy zt vu xz iv uy jt','the centered determinant equals the cube of the argument less the argument times the sum of the three opposite products and less the sum of the two oriented products'),
    ('234 480 575','gram_characteristic','tri rs rh','on a signed triple the centered determinant graph is the cubic with the three pair readings and the loop plus its adjoint'),
    ('235 237 481 576 643','gram_packet_cubic','tri rs rl','each scalar argument admits the shift by minus one and a characteristic reading given exactly by the centered cubic at that shift'),
    ('235 240','gram_constant','vol eh','at shifted argument minus one the characteristic reading is precisely the negative of the normalized determinant'),
    ('237 239','rank_cubic_compare',"one two rk rk'",'with fixed pair readings and argument two cubic values agree on rows exactly when the sums of the two orientations agree'),
    ('238','gram_triangle_gauge','ia jb kc ni nj nk','three independent nonzero lift changes preserve the three pair readings, the loop and the normalized determinant together'),
    ('238','gram_cubic_gauge','tri ia jb kc ni nj nk rh','nonzero lift changes preserve the entire characteristic graph at each aligned shifted argument'),
    ('239','phase_cubic','','two compact affine triples with matching pair readings have different determinants and realize different characteristic values at every aligned argument'),
    ('239','phase_disjoint','','the two compact examples with matching pair readings admit no equal characteristic readings at a common argument'),
    ('240','gram_specialization','tri pa pb pc','on positive diagonals the six amplitudes form three adjoint pairs realizing the pair moduli, ordered product, determinant and centered cubic'),
)

# Claims about arbitrary finite packets often have a strict low-order
# analogue. State its size and normalization explicitly at each use.
PACKET_COMPARISONS = (
    ('108 622','hs_reversed_read','law au bv','a signed reversal preserves the pair modulus and quadrance of the two represented points'),
    ('108 622','cycle_reverse','path law related xy','the signed cycle on the transformed family is the adjoint of the original cycle on its nonzero domain'),
    ('108 622','gram_reverse','law one two three four rs','on four related representatives reversal carries the cross-ratio graph to its adjoint'),
    ('78 202 253','triangle_phase','ni nj nk first second third rc ab uc rs vt','three entries transformed by diagonal congruence have an ordered product differing by a positive factor and exactly the same unit phases'),
    ('203 290 567','diagonal_root','pos','a positive diagonal reading admits a positive square root'),
    ('203 290 568','amplitude_exists','hp hq ha ra','an aligned raw entry can be divided by the positive diagonal roots at its endpoints'),
    ('203 290 567 568','amplitude_product','single h hp hq pq','multiplying an amplitude by any corresponding product of diagonal roots recovers a raw entry on a table single valued on rows'),
    ('204 477 569','endpoint_phase','ri ni','each nonzero aligned factor has a unique unit phase after extracting its positive magnitude'),
    ('204','diagonal_covariance','atx unit pr rp old rm','the positive root of a transported diagonal can be obtained by multiplying the original root by the magnitude of its factor'),
    ('204 477 569 636','amplitude_covariance','atx aty move pi pj','transport of the two diagonal entries and one mixed entry induces transport of the amplitude by the two unit phases'),
    ('204 674','gram_cubic_gauge','tri ia jb kc ni nj nk rh','on three represented lifts the characteristic graph with outgoing normalization is invariant at every aligned argument'),
    ('206 570','normalized_word','path axis single pos h g','the individual normalized closed product times the product of the visited positive diagonals equals the raw closed product'),
    ('206 570','index_routes','power','every positive power supplies a recursion over edge words of the same length'),
    ('206 570','index_normalized_trace','sum axis single pos power routes','for aligned entries unique on rows with positive diagonals the amplitude power trace equals the sum of raw closed products divided by the product of the diagonals at every visit'),
    ('206','automorphy_ratio','path axis single total pos','for a total table with positive diagonal the closed product of amplitudes has the same unique value as a product of outgoing ratios'),
    ('207 570','gram_normalized_at','first second third uv iw det','for a three-point block the outgoing determinant times the signed diagonal product equals the raw determinant wherever that product is nonzero'),
    ('207 570 479','gram_specialization','tri pa pb pc','with positive diagonals the three-point amplitude matrix has the outgoing determinant, the same opposite products and the same ordered loop'),
    ('207 674','gram_normalized_gauge','ia jb kc ni nj nk','the normalized three-point determinant is independent of the three nonzero lift factors'),
    ('209 212 484 581','incidence_minor','read','for two representatives the two by two determinant equals quadrance times the nonzero product of the two signed diagonals'),
    ('209 211 212 213 214 484 581','hs_projection','h xx','the residual after projection onto one pole has squared length equal to the input diagonal times the quadrance'),
    ('211 212 214 581 638','residual_gram','ra rb ny','for one nonisotropic base vector the projection coefficient and residual diagonal are respectively the mixed entry and the two by two determinant divided by the base diagonal'),
    ('212 214','hs_residual_gram','xx yy nj xy yx mn ij drop','in a given orthogonal decomposition the signed residual diagonal is the determinant divided by the pole diagonal'),
    ('213','hs_projective','nl nm la lx mb my','independent nonzero lift changes preserve the complete quadrance and pair modulus graph'),
    ('214','projector_drop','zz nd ra','the rank-one projector is precisely the component along the single base vector in the orthogonal decomposition'),
    ('218','hp_adjugate',"hf hg hh hc gh hf' fg hn cw dc",'for three columns the transpose applied to the cofactor action yields multiplication by the determinant'),
    ('219','hp_covariance','left g xu yv','changing two generators sends their pole to the adjoint determinant times that pole'),
    ('219','hp_line_basis','left right g h ni nj xu yv uw vc','two independent invertible changes of side generators preserve the graph of their exterior pair reading'),
    ('219 221 224','polar_sides','ra rb rc rd','the two side poles exist and their signed pair reading is exactly the exterior line reading'),
    ('221','join_pole','pol','the pole annihilates both generators and when nonzero spans all their common perpendiculars'),
    ('221 259','pole_eval_iff','pol cz','the determinant with a third column is exactly its pairing against the pole of the first two'),
    ('222 584','side_self','aa ab bb','the exterior self-reading of the two retained vectors equals the complementary principal minor of the triple'),
    ('222 584','polar_sides','ra rb rc rd','the side pole has the same diagonal as the exterior pair of retained vectors'),
    ('224','side_vertex','aa ab bb bc cc ac','two successive sides give the two principal minors and the mixed cofactor, with the normalized modulus and its exact denominator test'),
    ('224','side_ratio','left right mixed','the modulus times the product of the two self-minors equals the mixed minor times its adjoint when both self-minors are nonzero'),
    ('225 571','index_row','sum entry ru hi','each row of a Hermitian matrix on a finite enumeration has a unique action value on an aligned vector'),
    ('226','index_pair_diag','sum h','the standard label pairing on a vector with itself is a real square and vanishes precisely when every indexed coordinate vanishes on rows'),
    ('226','index_trace_real','sum h herm','the sum of the diagonal entries of a Hermitian packet is self-adjoint'),
    ('226','index_power_real','sum total herm power trace','any trace of a positive power of a total Hermitian table is self-adjoint'),
    ('226','hermitian_action','sum entry ru rv au av','a Hermitian matrix acting on two aligned label vectors gives the same standard pairing with the action in either slot'),
    ('226','hermitian_eigen','sum entry ru nz au sm','any eigenvalue on a label vector with a nonzero coordinate equals its adjoint'),
    ('226','hermitian_orthogonal','sum entry ru rv au av sm sn nv ne','label eigenvectors for two distinct eigenvalues have zero standard pairing when the second vector has a nonzero coordinate'),
    ('228','index_power_total','sum axis total power hi hj','total aligned entries supply a power entry on each included pair of labels at every positive length'),
    ('228','index_power_single','sum single power hi hj one two','single valued entries on rows give single valued power entries on rows'),
    ('228 478 572','index_walk_trace','sum axis power','summing the diagonal of a positive matrix power gives exactly the sum over closed walks of that length, including repeated labels and zero weights'),
    ('228','index_walk_real','sum total herm power trace','on a total Hermitian table the whole sum over closed walks of the same positive length equals its adjoint'),
    ('242 243 483 579','index_newton','sum axis tr sq power pair ss','for a finite square matrix of aligned entries the squared trace equals the trace of its square plus twice the sum of its principal two by two minors'),
    ('242 243 483 579','index_newton_total','sum axis','the two traces and unordered two by two principal minor sum exist and satisfy the second Newton identity on every finite matrix of aligned entries'),
    ('247','amplitude_reverse','h','reversing an amplitude gives its adjoint on positive diagonals'),
    ('247','amplitude_pair','h g','opposite signed form amplitudes multiply to the pair modulus'),
    ('247','compact_overlap','read','the compact normalized kernel entry is the cube of the normalized form entry'),
    ('247','partner_overlap',"bx by' read",'the normalized partner entry is the reciprocal cube of the form amplitude for ball points'),
    ('249 253','spoke_gauge','h na','at a fixed base a nonzero spoke has a unique positive magnitude and unit factor making the rescaled entry positive'),
    ('249','based_triangles','path diag spoke h','for nonzero spokes the ordered product of the based triangles differs from the nonzero cycle by a positive factor'),
    ('252 259 260 273','form_cauchy','xx yy nj xy yx ij mn','each compact two-point determinant at a nonisotropic pole is nonnegative and vanishes exactly on the span of that pole'),
    ('252 259 260','hp_gram_det',"ax by' cz vol dm aa bb cc",'the determinant of the three represented Gram columns is the coordinate determinant times its adjoint'),
    ('252 676','gram_triangle_identity','h','the three-point determinant is one minus the sum of pair readings plus the loop and its adjoint'),
    ('676','gram_constant','vol eh','the shifted characteristic graph at minus one gives the negative of the three-point determinant'),
    ('252 253 479','gram_unit_matrix','pa pb pc','three positive diagonals give unit representatives realizing all six normalized mixed entries'),
    ('252 253','gram_specialization','tri pa pb pc','on a positive-diagonal triple the normalized entries give the ordered loop and the stated three-point determinant'),
    ('252 253','gram_loop_gauge','ia jb kc ni nj nk','the ordered normalized loop is unchanged under three independent nonzero rescalings of the representatives'),
    ('253','triangle_norm','pa pb pc h','the squared modulus of a nonzero oriented triangle on positive diagonals is the product of its three pair moduli'),
    ('259 260','affine_multiple','','in affine compact coordinates proportional lifts are exactly equal rows'),
    ('268 271','compact_square','xx','every compact homogeneous diagonal, including a residual diagonal, is a real square'),
    ('268 273','hs_anisotropic','','a zero compact diagonal forces both coordinates to be zero on rows'),
    ('268','hs_norm','h lm la lx norm nr','rescaling a representative multiplies its signed diagonal by the scalar times its adjoint'),
    ('271','hs_decompose','xx yy nj xy yx mn drop','projection onto a single nonisotropic base splits the input diagonal into the removed diagonal and the orthogonal residual diagonal'),
    ('271','drop_zero_iff','yy nj drop','the residual vector is zero on rows exactly when the input belongs to the one-dimensional base'),
    ('273','ball_minimum',"bx by' h",'the pair reading for two ball points is at least one and attains one only on equal rows'),
    ('273','hs_ball','h','positivity of the negative-face affine diagonal tests membership in the open ball'),
    ('273','compact_positive','h','the compact affine diagonal is positive everywhere'),
    ('291','normalized_phase','path axis single pos raw','the normalized closed product exists and has exactly the same unit phases as the raw product on positive diagonals'),
    ('291 681','normalized_cross','axis single pos','positive diagonal normalization preserves the whole four-point cross-ratio graph including zero numerators'),
)

# These determinant, label and character comparisons leave the representation
# spaces and the group quotient isomorphism open.
BAND_COMPARISONS = (
    ('150 151','rank_read_total','rz vol frame','given determinant-one inputs, scaling the three columns by z squared and the two by z cubed produces a common determinant'),
    ('150 151 153','rank_read_lock','vol frame read','the two scaled determinants agree on rows and equal one exactly when the scalar is a sixth root'),
    ('159 160','rank_embed','rr rs frame nd','inserting the reciprocal of a nonzero two-column determinant on the first line gives a three-column block of determinant one'),
    ('152','six_ranks','h','the internal period is the product of the counts two and three'),
    ('152','six_power_iff','h rz','the equation defining the central scalars is exactly sixth power one on the axis'),
    ('152','sixth_norm','root','each sixth root has unit norm'),
    ('152','sixth_pair','','the recovered arithmetic constructs two roots of the primitive quadratic with sum and product one'),
    ('152','sixth_cases','pair neg root','every sixth root is among the signed unit and the two signed quadratic roots up to rows'),
    ('152','sixth_cycle','pair h neg ux vy','the chosen quadratic root returns to one in six steps and no earlier positive step'),
    ('151 152','sixth_distinct','h pair neg ux vy','the first six powers of the quadratic root occupy pairwise distinct rows'),
    ('151 152','sixth_list','pair neg ux vy','a scalar is a sixth root exactly when it is on one of the six listed rows'),
    ('152','sixth_primitive','pair h fixed','every nonnegative exponent returning the chosen root to one is a multiple of six'),
    ('152','weight_value_total','root hm','every signed count has a value at each sixth root'),
    ('152','weight_value_unique','root first second','two readings of a signed power agree on rows'),
    ('152 295','weight_value_sum','root first second ab','evaluating a sum of weights is equivalent to multiplying their scalar readings'),
    ('153','weight_descent','h hm','the scalar action of a signed count is trivial on all sixth roots exactly at multiples of six'),
    ('161','band_central_total','','the central weight relation constructs the sum of twice the first label and the second'),
    ('161','band_central_single','left right','the central weight is unique on rows'),
    ('161 164','band_central_whole','ha hk weight','a signed exponent and a nonnegative rank give a signed central weight'),
    ('162 164 283 474 562 563','band_piece','km','a rank within the level yields a count complement n, exponent minus n and a central weight'),
    ('162 283','band_segment','hl le','the possible nonnegative ranks up to the level have an explicit enumeration with one more entry than the level'),
    ('163','band_triangle','hl le','the sum of k plus one over the interval from zero to the level has double equal to the product of the two next counts'),
    ('163 194','band_sum_laws','','one enumeration witnesses the triangular, square and cubic totals for every internal level'),
    ('164 165 563','band_bidegree','ee pe nk na wa mm','with exponent minus n and n plus k equal to m the central weight plus twice m equals three times k'),
    ('165','band_adjacent','ee pe nk na jl jb wa wb kl','raising the rank by one at a fixed level adds exactly three to the weight'),
    ('166 167 475 564','weight_compensate','h ha hk hx weight sum','a signed compensator plus the central weight acts trivially exactly when their sum is divisible by six'),
    ('166 564','band_piece','km','on a bidegree label the exponent used in twice the exponent plus the rank is minus the count complement'),
    ('168 565','band_tensor_total','ha hb hj jk jl','each common index j within both ranks gives a tensor label with exponent a plus b plus j and rank k plus l minus twice j'),
    ('169','band_tensor_weight','wa wb prod xy','each tensor label has central weight equal to the sum of the two original weights'),
    ('168 169 565','band_tensor_common','ha hk hb hl wa wb','a single signed weight works for all tensor indices from zero through the smaller rank'),
    ('176 180 546 632 672','band_dimension_sum','seg le nn dn total','the sum of rank plus one on the label square equals the cube of the interval count'),
    ('176 177 180 194 285 473 546 561 632 672','grid_size_laws','','one enumeration gives the square as the cell count and the cube as the unique sum of rank plus one'),
    ('177 194 285 473 561','band_counts','seg nn dn','the double sum of ones on the grid is the square of the segment count and the sum of that count is its cube'),
    ('179 467 555','band_cell_iff','','cells with two count complements are exactly the pairs of counts bounded by the level'),
    ('179 467 555','band_label_total','','given r and the complement v of s the rank r plus v, exponent r minus twice v and weight all exist'),
    ('179 467 555','band_label_unique','hr hv left right','the count inputs determine both labels uniquely'),
    ('179 180 467 555 672','band_injective','cell left right other','the two labels recover both grid indices at the same level'),
    ('180','band_dimension_pair','le nn first second','the two rank plus one readings at transposed cells sum to twice the interval count'),
    ('181','band_origin','hl','the corner with first index zero and second index equal to the level has both labels zero'),
    ('181','band_corner','cell lab','rank zero forces that corner and exponent zero, and the corner forces rank zero'),
    ('182 556','band_read','ee me cell lab weight','the signed grid weight equals three times the sum of the indices minus three times the level'),
    ('182','band_parity','h cell lab weight','a grid weight acts trivially on the sixth roots exactly when the sum of its two indices minus the level is even'),
    ('183 184 468 557','band_tensor_dual','ha hk wa','the dual label keeps the rank, negates the sum of exponent and rank and negates the weight'),
    ('184','band_piece','km','a bidegree label starts with exponent minus n for the complementary count n'),
    ('185 186 469 558','band_flip','cell','replacing the indices by their exchanged complements gives another cell at the same level'),
    ('185 186 469 558','band_dual','lab weight','exchanging the first index and the second complement keeps rank, replaces the exponent by minus the sum of exponent and rank, and negates weight'),
    ('187 470 559','weight_value_inverse','root first second ab','opposite weights have reciprocal values on each sixth root'),
    ('188','weight_negate','mn','trivial action on the sixth roots is preserved and reflected by negating a signed weight'),
    ('190','band_tensor_opposite','ap pk bq ql prod','dualizing both input labels gives the dual output label at the same tensor index and the same output rank'),
    ('296','weight_tensor','mn left right','a sum of two signed weights with trivial action again has trivial action'),
    ('296','band_tensor_common','ha hk hb hl wa wb','all allowed tensor labels share the sum of the two signed central weights'),
)

# One source item can combine several kinds of claim. Mark the comparison
# by the theorem actually used, including for repeated displays.
BAND_CONVENTIONS = {
    name:label for label,names in (
        ('determinant calculations only','rank_embed rank_read_total rank_read_lock'),
        ('sixth roots on rows',
            'six_power_iff six_ranks sixth_cases sixth_cycle sixth_distinct sixth_list sixth_norm sixth_pair sixth_primitive'),
        ('signed characters on sixth roots',
            'weight_value_inverse weight_value_sum weight_value_total weight_value_unique '
            'weight_descent weight_compensate weight_negate weight_tensor band_parity'),
        ('central weight arithmetic',
            'band_adjacent band_bidegree band_central_single band_central_total band_central_whole band_read'),
        ('bidegree labels only','band_piece band_segment'),
        ('tensor and dual labels only',
            'band_tensor_common band_tensor_dual band_tensor_opposite band_tensor_total band_tensor_weight'),
        ('grid labels only',
            'band_cell_iff band_corner band_dual band_flip band_injective band_label_total band_label_unique band_origin'),
        ('finite label counts',
            'band_counts band_dimension_pair band_dimension_sum band_sum_laws band_triangle grid_size_laws'),
    ) for name in names.split()
}

PROJECTIONS = (
    ('5','signed_base','dxy p','the affine denominator is the unit plus the signed pairing'),
    ('5','chart_base_sum','base pu xu next','moving the first point changes the denominator by evaluation of the increment'),
    ('6','tower_bases','','normalized form amplitudes square in norm to the pair readings on the compact chart and in the ball'),
    ('9','response_iff','','the first coefficient equations of the rational chart give exactly the metric operator'),
    ('9','metric_domain','','each direction has a unique response on rows precisely off the denominator zero set'),
    ('9','chart_step','base nd xu next nn','an exact secant relation holds when both endpoint denominators are nonzero'),
    ('9','response_remainder','base dp h pu step xi change pj next nq tt av ks','after clearing the denominator the first-order formula has an exact quadratic remainder'),
    ('9','metric_tensor','base h pu uk xk vk dd ig ac db','pairing the response with a second direction gives the mixed tensor formula with denominators cleared'),
    ('9','tangent_total','base nd','every pair of tangent directions has a reading when the denominator is nonzero'),
    ('9','tangent_formula','base h uv uy xv lr tm dd ia db','the lowered response satisfies the signed metric formula after multiplication by the denominator squared'),
    ('9','tangent_adjoint','h g','exchanging both the points and the tangent directions conjugates the metric reading'),
    ('9','normal_read','base nd vx vv dv da','along the perpendicular direction the denominator multiplies its squared length when the input is scaled by that denominator'),
    ('9','positive_chart_iff','base','positive readings on every nonzero direction are equivalent to positivity of the diagonal denominator'),
    ('9','chart_faces','','the compact chart has a positive form everywhere and the negative chart has a positive form exactly on the open ball'),
    ('10','curvature_total','base nd','each choice of directions gives a mixed connection coefficient off the pole'),
    ('10','curvature_operator','gu gv jp jq','the coefficient is the sum of the two directions weighted by signed probes of their responses in crossed order'),
    ('10','tensor_total','base nd','all four directions admit a curvature reading off the pole'),
    ('10','tensor_unique','h g','two curvature readings for the same points and directions are equal'),
    ('10','curvature_tensor','','lowering the mixed connection coefficient gives precisely the signed sum of two products of metric readings'),
    ('10','curvature_laws','','one frame gives the curvature formula, its domain and both contractions on the two signs'),
    ('11','tensor_bisection','hu hv vu','the bisectional reading is the signed sum of the product of diagonal readings and the squared norm of the mixed reading'),
    ('11','tensor_section','base pd nu hu sq two','for a nonzero direction in a positive chart the sectional numerator equals signed two times a nonzero squared diagonal'),
    ('12','curvature_rank','gu','conjugating the coefficient by the response gives the sum of a scalar operator and a term of rank at most one'),
    ('12','trace_rank','h','the sum of the two diagonal components of this operator is three times the signed probe'),
    ('12','ricci_contract','','contraction of the last two slots with the inverse columns equals the operator trace'),
    ('12','ricci_tensor','h aa ba','the Ricci contraction is signed three times the metric reading'),
    ('12','scalar_tensor','base nd two three six','the second contraction is signed six wherever the denominator is nonzero'),
    ('12','scalar_regular','','a scalar contraction exists exactly off the pole'),
    ('12','ricci_weight','two three','removing the face sign from the Ricci reading on the unit at the origin singles out three'),
    ('13','area_all','det linear xy xp yq dn','the determinant on the frame measures change of area for a graph respecting frame combinations'),
    ('13','response_det','','the first coefficient graph and the metric operator have identical plane determinants'),
    ('14','tilt_area','base uv up vq da','the rank-one update scales every oriented area by the affine denominator'),
    ('14','column_power','two three base','scaling both image columns gives the third power of the denominator'),
    ('14','metric_det','base dc','the forward determinant multiplied by the denominator cube is the unit'),
    ('14','metric_density','base pd','positive denominators give a positive determinant reciprocal to the backward determinant'),
    ('14','curvature_weight','','the weight read by the Ricci contraction on either face agrees with the power selected by the compact determinant test'),
    ('14','ricci_area','','columns reconstructed from Ricci readings give the backward determinant including the zero column convention at a pole'),
    ('15','radial_density','','the compact determinant is the squared radial amplitude and the ball determinant is the reciprocal squared radial amplitude'),
    ('23','shell_equations','xx','one squared radius gives both signed affine form diagonals'),
    ('24','shell_radius','xx','unique nonnegative square root of the self-pairing, including zero'),
    ('24','shell_compact_range','','the compact diagonal attains exactly the values at least one'),
    ('24','shell_ball_range','','the ball diagonal attains exactly the positive values at most one'),
    ('24','shell_sum','plus minus two','the two signed form diagonals sum to twice the recovered unit'),
    ('24','shell_scale',"plus minus plus' minus' cp cm",'common rescaling of the signed form diagonals forces the unit multiplier'),
    ('24','shell_boundary','xx minus','vanishing of the signed denominator detects squared radius one'),
    ('24','shell_squeeze','xx minus bx na aa','the ball denominator lies between the gap from radius one and twice that gap'),
    ('24','shell_tolerance','pa','a single positive half-tolerance works uniformly throughout the ball'),
    ('24','shell_limit','','for indexed ball points the denominator tends to zero exactly when the radius tends to one in the internal order'),
    ('25','shell_value','read px py','affine amplitude from the positive roots of the two diagonals'),
    ('26','shell_value','read px py','the squared amplitude is the pair reading, including mixed zero'),
    ('27','compact_overlap','read','the normalized compact entry is the cube of the form amplitude'),
    ('27','partner_overlap',"bx by' read",'the normalized ball entry is the genuine inverse cube of the form amplitude'),
    ('28','cycle_amplitude','path diag h','positive diagonal normalization gives the same product as the outgoing ratios'),
    ('29','hs_same_group','','the two returned tables have the same comparison actions and isometries'),
    ('29','frame_complete','xx live','each nonzero direction admits an orthogonal companion of equal squared length'),
    ('29','frame_expansion','basis','every point is a linear combination of the two frame directions'),
    ('29','frame_action','s t','one simultaneous action carries either equal-length frame to the other'),
    ('29','frame_action_unique','t r s ru rv su sv','agreement on the two frame images determines the comparison action'),
    ('29','shell_orbit','xx','sharing a diagonal on either table is equivalent to equal squared radius and to a common orbit'),
    ('29','frame_origin','a z','every comparison action fixes every representative of the origin row'),
    ('29','frame_phase','s t','orthogonal companions of a given direction differ by a unit'),
    ('29','fix_classify','s r fix','on a nonzero frame the stabilizer of the first direction has a unique unit label'),
    ('29','fix_realize','s unit','each unit label is realized by a simultaneous stabilizer action unique up to relation equivalence'),
    ('29','fix_compose','r s ab','composition of stabilizer actions multiplies their labels'),
    ('31','amplitude_unique','single h g','normalized table readings determined uniquely on the positive diagonal domain'),
    ('32','compact_overlap','read','the squared modulus of the compact overlap equals the cube of the pair reading'),
    ('32','partner_overlap',"bx by' read",'the squared modulus of the partner overlap inverts the cube of the ball pair reading'),
    ('35','tower_bases','','the weight-one bases are the compact form and the genuine reciprocal on the ball, with their normalized amplitudes'),
    ('35','weight_root','h p','positive diagonal roots lift to every recovered power'),
    ('36','weight_normal','single h ck','normalization of a power is the corresponding power of the normalized entry, including zero entries'),
    ('36','weight_norm','n p m','taking squared modulus commutes with powers'),
    ('37','determinant_exponent','two three','a trial power matches the backward determinant at the compact unit exactly at weight three'),
    ('37','weight_faces','two three','both returned tables use weight three, with the specified zero convention at the partner pole'),
    ('37','compact_overlap','read','the compact normalized amplitude is the cube of the form amplitude'),
    ('37','partner_overlap',"bx by' read",'the ball normalized amplitude is the inverse cube of the form amplitude'),
    ('38','weight_add','single h g kl','adding weights multiplies two entries of the same base table at the same pair'),
    ('38','weight_amplitude_add','single h ck cl kl a₁ a₂','adding weights multiplies the corresponding normalized entries'),
    ('39','tower_laws','single','closed nonempty words evaluate normalized entries at a common weight'),
    ('40','weight_word','single path ck old','a represented nonempty path product, including a cycle, lifts uniquely to its power at each weight'),
    ('41','chart_laws','','one frame gives the weight, normalization and closed path laws for both choices of base'),
    ('73','triangle_ratio','h','three mixed entries divided by three diagonals on the nonzero cycle domain'),
    ('79','cycle_domain','path ha','the visited outgoing diagonals and mixed entries are exactly the nonzero conditions'),
    ('79','cycle_unique','path h g','a signed product on the given walk has only one reading'),
    ('79','compact_cycle','path','only visited mixed entries need testing on the compact affine chart'),
    ('79','ball_cycle','path ball','every word in the open ball has a partner reading'),
    ('80','cycle_pair','','the two-edge product is precisely the nonzero repeated cross-ratio'),
    ('80','triangle_cycle','','the three-edge product is precisely the ordered triangle graph'),
    ('81','cycle_scale','path change','independent nonzero changes of homogeneous representatives preserve the whole reading'),
    ('82','compact_holonomy','path h','product of normalized compact table entries equals the cube of the signed product'),
    ('82','partner_holonomy','path ball h','on the open ball the partner product is the inverse cube of the signed product'),
    ('84','spoke_gauge','h na','each nonzero spoke determines a unique positive length and unit multiplier'),
    ('84','based_triangles','path diag spoke h','on positive diagonals the based triangle product is the cycle times a positive factor'),
    ('98','gram_domain','ra rb rc rd','exact domain for four homogeneous representatives including the affine chart'),
    ('98','gram_unique','one two','a defined Hermitian cross-ratio has a unique value'),
    ('98','gram_chart','rr','every scalar occurs on both homogeneous faces'),
    ('99','gram_scale','ra rb rc rd ni nj nk nl one two three four','four independent nonzero changes of representatives preserve the signed graph'),
    ('101','cross_diagonal','ni nj nk nl rk rl ik jl il jk ia jb kc ld ra rc','row and column factors cancel on the four entries actually transformed'),
    ('102','gram_mirror','ra','coordinate mirror exists and is involutive on rows'),
    ('102','reversal_laws','','signed pairing reversal and conjugate-linear bijection on rows'),
    ('102','hs_reversing_rigid','law all','total signed reversals are conjugate linear and bijective on rows'),
    ('103','hs_reversed_read','law au bv','preservation of both normalized pair readings wherever defined'),
    ('103','gram_read','','the repeated cross-ratio is exactly the pair reading'),
    ('103','gram_unit','read','compact pair modulus one exactly at zero quadrance'),
    ('104','cycle_reverse','path law related xy','the signed product on a related packet is conjugated'),
    ('105','triangle_reverse','law related xy','the nonzero oriented triangle reading is conjugated'),
    ('106','gram_transpose','rs h','interchanging the two ordered pairs conjugates the value'),
    ('106','gram_reverse','law one two three four rs','conjugation under any signed pairing reversal'),
    ('110', 'polar_row_iff', 'ra rb', 'incidence columns determine projective points'),
    ('111', 'incidence_columns', 'one two', 'incidence is unchanged under replacement of both columns'),
    ('112', 'polar_read_iff', 'ra rb rc rd ac bd', 'the signed point-pole reading descends including its domain'),
    ('113', 'incidence_minor', 'read', 'zero modulus detects incidence and quadrance clears to the determinant'),
    ('114', 'bisector_total', 'rc ra rb', 'bisector value exists uniquely on rows including null probes'),
    ('114', 'bisector_minor', 'one two', 'raw bisector polynomial from two focus readings'),
    ('115', 'bisector_gap', 'left right sg', 'exact denominator for the difference of moduli'),
    ('115', 'bisector_iff', 'left right', 'the zero locus is equality of the normalized pair moduli on their domain'),
    ('116', 'bisector_scale', "h lc lz pa px qb qy ln pn qn vt ur is'", 'independent scaling of all three representatives'),
    ('116', 'bisector_projective', "rc ra rb rc' ra' rb' probe one two", 'descent of the full zero locus without a nonnull probe condition'),
    ('118', 'bisector_motion', "law cz ax by'", 'polynomial invariant on related points'),
    ('118', 'bisector_image', "law all ax by' rc'", 'the image of each level is the full level on rows'),
    ('121', 'residual_gram', 'ra rb ny', 'signed residual and Gram norm'),
    ('122', 'hs_projection', 'h xx', 'normalized readings and their exchange'),
    ('123', 'hs_projection', 'h xx', 'both signed ratios'),
    ('123', 'polar_minimum', 'xy', 'compact attainment and equality cases'),
    ('123', 'polar_least_iff', 'xy', 'unique compact least quadrance'),
    ('126', 'side_self', 'aa ab bb', 'self-determinant of a represented side'),
    ('128', 'join_of_span', 'ha hb hu hv same', 'equal spans imply equal joins'),
    ('128', 'join_ray_iff', 'ab uv', 'equal joins exactly when the poles are proportional by a nonzero scalar'),
    ('128', 'join_line_iff', "ax by' fu gv ux vy wu zv left right", 'equal joins preserve the full line reading graph'),
    ('129', 'side_minor_iff', 'ac ad bc bd', 'mixed determinant on the four point readings'),
    ('129', 'side_ratio', 'left right mixed', 'exact ratio and denominator test'),
    ('130', 'side_motion', "law ax by' cu dv", 'covariance on represented exterior pairs'),
    ('130', 'side_line_motion', "law ax by' cu dv", 'covariance of the normalized graph'),
    ('132', 'side_vertex', 'aa ab bb bc cc ac', 'consecutive sides at a common vertex'),
    ('133', 'polar_sides', 'ra rb rc rd', 'incident poles and exterior spread on recovered coordinates'),
    ('133', 'volume_spread', "first second n₁ n₂ ax by' cu dv left right", 'two independent nonzero volume choices'),
    ('134', 'det_volume', '', 'the recovered determinant is an alternating volume'),
    ('134', 'volume_classification', 'law', 'every alternating volume is a scalar multiple on the recovered carrier'),
    ('134', 'unit_volume_iff', 'law', 'exact oriented unit reading characterizes determinant'),
    ('135', 'hp_wrong_slot', '', 'first-slot pole formula ruled out for the standard frame'),
    ('135', 'volume_pole', 'law pol', 'pole in second slot and uniqueness on rows'),
    ('136', 'join_pole', 'pol', 'independence and the common perpendicular including null poles'),
    ('136', 'volume_polar', 'law live pol other', 'nonzero volume preserves pole incidence'),
    ('137', 'hp_scaled_mixed', 'left right h rk lm ml mt mp mz ms nk', 'conjugated mixed determinant with volume norm factor'),
    ('137', 'hp_scaled_norm', 'left h lm ml mt mp nr', 'diagonal norm with volume norm factor'),
    ('138', 'volume_spread', "first second n₁ n₂ ax by' cu dv left right", 'normalized pole and exterior readings coincide'),
    ('139', 'hp_covariance', 'left g xu yv', 'change of basis acts by adjoint determinant'),
    ('139', 'volume_motion', 'law all', 'matrix recovery and pole action by adjoint determinant'),
    ('140', 'volume_gram', "law ax by' cz", 'squared volume equals Gram determinant times unit norm'),
    ('142','cross_domain','he ha hb hc hf','exact domain of the four-bracket quotient'),
    ('142','cross_unique','one two','single-valued line reading'),
    ('142','cross_chart','rr','every scalar occurs on a fixed transverse plane'),
    ('143','cross_volume','law unit nl he ha hb hc hf','independence of the inducing nonzero alternating volume'),
    ('143','cross_transverse','one nd two nt ha hb hc hf ga gb gc gf','independence of the transverse vector on a common span'),
    ('143','lift_add','he ha nl la ke bc','nonzero scaling and translation along the pole preserve each join'),
    ('143','cross_lifts','he ha hb hc hf hu hv hy hz au bv cy fz','invariance under four independent changes of representatives'),
    ('144','cross_matrix','det nl he ha hb hc hf ex ax bx cx fx','transport by a three-column matrix with nonzero determinant'),
    ('145','pencil_at','he au bv cy fz','the pencil value is computed on any representatives of the four incidence sets'),
    ('146','normalized_eval','law unit pp pa ld nj sc yz','the normalized pole represents the signed functional at every probe'),
    ('147','normalized_span','pp nd pa na nj sc','intersection equals the complement span, also for nonzero null points'),
    ('147','normalized_bracket','law unit pp pb ld nj lm km left right vol ab kb','bracket conjugation with a common factor'),
    ('147','complement_laws','','construct nonzero normalization and conjugation factors for the entire plane'),
    ('148','pencil_conjugate',"ep pp nd ax by' cz ft pa pb pc pf rs",'signed polarity conjugates the cross-ratio on the full domain'),
    ('148','pencil_graph',"ep pp nd ax by' cz ft pa pb pc pf read",'a line reading determines its pencil value'),
    ('148','pencil_turn','','an explicit quarter-turn reads as its distinct negative on either face'),
    ('149','pencil_compatible','one two','line agreement is equivalent to a common pencil value on the joint domain'),
    ('208','amplitude_reverse','h','conjugation swaps endpoints of a normalized form entry'),
    ('208','amplitude_pair','h g','on positive diagonals two reverse amplitudes multiply to the pair reading'),
    ('215','hs_decompose','xx yy nj xy yx mn drop','orthogonal residual splits the diagonal for a single nonnull pole'),
    ('215','compact_square','xx','every compact residual has nonnegative diagonal'),
    ('215','drop_zero_iff','yy nj drop','zero residual on rows is membership in the represented span of one pole'),
    ('216','hs_projection','h xx','one-pole residual divided by the input diagonal is the quadrance'),
    ('216','hs_laws','h','the quadrance and the pair reading add to the unit'),
    ('250','compact_packet','aa','all and only closed disk entries occur between compact unit vectors'),
    ('250','unit_orbit',"an' bm",'equal squared moduli exactly characterize a change by one unit, including at zero'),
    ('250','gauge_packet','unit ua xx xy','changing the first vector by a unit realizes the entry change'),
    ('251','ball_cauchy','ball xx yy xy yx ij ab','reversed determinant bound when the first affine point lies in the ball'),
    ('251','ball_minimum',"bx by' h",'ball pair reading is at least one with equality exactly on equal rows'),
    ('251','ball_range','','every squared modulus at least one occurs against the origin'),
    ('269','hs_anisotropic','','only the homogeneous zero row has zero compact diagonal'),
    ('270','form_cauchy','xx yy nj xy yx ij mn','compact determinant is nonnegative and detects span membership at a nonnull pole'),
    ('274','hs_reverse_sign','h','reversing a signed pair reverses the additive inverse relation for the negative sign'),
    ('275','an_fixed','xy','a scalar and its additive opposite agree precisely on the zero row'),
    ('275','shell_fixed','plus minus','the two signed form diagonals coincide exactly on the origin row'),
    ('276','shell_equations','xx','the two affine input denominators for radial contrasts, without logarithms'),
    ('276','hs_ball','h','the ball is the positivity domain of the negative-sign denominator'),
    ('277','shell_unit','','on each returned table the diagonal equals the unit exactly at the origin row, without a Taylor expansion'),
    ('303','companion','uu phase','a prescribed unit anchor and phase give a unique companion on rows, with unit length derived'),
    ('303','carried_next','s neg','the next frame has the same determinant and recovers the old anchor as its companion'),
    ('303','turn_build','s','one action for both original tables sends the frame to the reconstructed frame'),
    ('303','turn_unique','s r t','two actions satisfying the frame rule agree at every pair of names'),
    ('303','action_ball','r','the common action preserves the open ball in both directions'),
    ('303','section_column','act dom tu','a section label is carried by the same action including the evaluation domain'),
    ('303','section_scale','m','a transported section keeps its scalar coefficient'),
    ('303','section_add','m n','adding sections commutes with transport'),
    ('303','section_pull','act dom f','finite section transport equals pullback independent of presentation'),
    ('303','section_return','act dom f','the reversed action undoes transport on all finite section readings'),
    ('303','value_laws','','the two domains have nonempty section spans with unique evaluations'),
    ('303','frame_marker','s r','a marker of squared radius one half moves to a perpendicular label and changes both columns'),
    ('304','event_faces','','either table defines the same event rule for a carried family'),
    ('304','turn_regenerate','s r ux','reconstructing the generator at the successor returns the original action'),
    ('304','frame_square','s r','two applications give exactly the additive opposite on the entire label plane'),
    ('304','frame_four','s r xa ab bc cy','every nonzero row first returns after four steps'),
    ('304','event_closed','same dom s r valid step','one step gives a valid next frame and a section family still in the finite span'),
    ('304','history_iff','act dom same path s r valid','matching powers of the event and the initial operator give the same transport relation'),
    ('304','history_pull','same dom path s r valid','every positive iterate exists and is unique on rows and all section evaluations'),
    ('304','history_four','same dom s r valid','four events return the state up to row and evaluation agreement'),
    ('304','event_cycle','same dom s r valid','the third of three admitted intermediate states is an actual predecessor'),
    ('304','frame_laws','','one model supplies the unit example and all choices of unit anchor and phase on both faces'),
    ('331','raw_scale','ka lb kp lq ca cb','a common scale on two raw diagonals at possibly different points is one, with no integral pairing'),
    ('332','frame_skew','s r xp yq py xq','the two mixed evaluations for the frame turn are negatives'),
    ('332','frame_hamiltonian','s r','composing the frame turn with either scalar turn gives a self-adjoint involution on the two tables'),
    ('371','radial_density','','the squared amplitude to the origin gives the reciprocal kernel diagonal on each face in its domain'),
    ('403','variation_remainder',"xu initial change pu pv bu at' ic next",'the first coefficient of the backward map has an exact quadratic remainder'),
    ('403','connection_cleared','base h pu pv dc','the denominator times the negative connection coefficient gives the two weighted directions'),
    ('403','connection_secant','change yj next first second base cl dr','the mixed coefficient satisfies the exact finite difference identity between regular endpoints'),
    ('425','curvature_tensor','','the repeated four-direction identity uses the same signed metric product formula'),
    ('426','ricci_tensor','h aa ba','the repeated Ricci identity has the same signed factor of three'),
    ('494','curvature_tensor','','the invariant ledger repeats the signed sum of two metric products'),
    ('495','tensor_section','base pd nu hu sq two','the sectional coefficient is signed two in a nonzero direction of a positive chart'),
    ('495','ricci_tensor','h aa ba','the first contraction multiplies the metric by signed three'),
    ('495','scalar_tensor','base nd two three six','the complex trace is signed six off the pole'),
    ('591','curvature_tensor','','the concluding tensor identity uses the same two metric products'),
    ('604','scalar_face','h g','the scalar readings agree on rows exactly when the signs agree'),
    ('688','scalar_face','h g','scalar curvature distinguishes the two signs wherever the readings exist'),
    ('688','metric_det','base dc','the determinant of the forward response solves the reciprocal equation for the denominator cube'),
    *((key,name,left,claim) for keys,name,left,claim in LIFT_COMPARISONS for key in keys.split()),
    *((key,name,left,claim) for keys,name,left,claim in GRAM_COMPARISONS for key in keys.split()),
    *((key,name,left,claim) for keys,name,left,claim in PACKET_COMPARISONS for key in keys.split()),
    *((key,name,left,claim) for keys,name,left,claim in BAND_COMPARISONS for key in keys.split()),
)


def projection_rows(items, proofs, applied):
    check(BAND_CONVENTIONS.keys()=={r[1] for r in BAND_COMPARISONS},'missing band convention')
    suffixes = {n.rsplit('.RH.', 1)[-1]:n for n in proofs if '.Joint.RH.' in n}
    for short in ('hs_reversed_read','hs_reversing_rigid','hs_laws','hs_anisotropic',
                  'hs_same_group','hs_reverse_sign','an_fixed','hs_ball'):
        # Cite the signed checkpoint directly for the general comparison results.
        [full] = [n for n in proofs if n.endswith('.Joint.'+short)]
        check(short not in suffixes,'ambiguous signed theorem '+short)
        suffixes[short] = full
    for name in ['projection_laws','projection_from_datum','projection_model',
                 'projective_laws','projective_from_datum','projective_model',
                 'bisector_laws','bisectors_from_datum','bisector_model','complement_laws','pencil_laws','pencils_from_datum','pencil_model',
                 'reversal_laws','reversal_from_datum','reversal_model','cycle_laws','cycles_from_datum','cycle_model',
                 'bound_laws','bounds_from_datum','bound_model','shell_laws','shell_limit',
                 'shared_frame','value_laws','frame_laws','frames_from_datum','frame_model',
                 'area_selection','area_from_datum','height_presentation_from_datum','height_presentation_closure',
                 'axis_height_model','chart_laws','chart_return_from_datum','chart_model',
                 'ricci_from_datum','curvature_laws','curvature_from_datum','curvature_closure','curvature_model',
                 'transport_laws','automorphy_laws','automorphy_shared','automorphy_from_datum','automorphy_model',
                 'grid_laws','tensor_laws','grid_size_laws','band_sum_laws','band_laws','band_from_datum','band_model',
                 'gram_laws','gram_from_datum','gram_model','center_laws','projector_laws','projector_from_datum','projector_model']:
        n = suffixes.get(name)
        check(n in proofs and (not proofs[n] if name.endswith('_model') else
              applied.get(n,[[]])[0]==list(range(len(proofs[n])))),
              'unverified projection package '+name)
    rows = []
    for key,name,left,claim in sorted(PROJECTIONS, key=lambda row:int(row[0])):
        item = items[key]
        category = 'definition' if key in ('5','6','13','23','25','31','35','39','41','42','73','74','79','85',
            '89','98','102','110','112','114','134','135','142','145','146','149','150','152','159','161','164','166','187',
            '203','211','218','225','233','237','247','274','276','283','290','295') else 'assertion'
        source = 'FPL' if key in ('303','304','314','315','316','331','332','371') else 'CDI'
        if key in ('314','315','316','331','332','371','403','425','426','446','447','451','452','453','454',
                   '467','468','469','470','473','474','475','477','478','479','480','481','483','484','494','495',
                   '500','505','506','507','508','509','510','511','516','517','518','519','539','546','555','556',
                   '557','558','559','561','562','563','564','565','567','568','569','570','571','572','575','576',
                   '577','579','581','584','591','604','612','615','616','617','619','621','622','632','636','638',
                   '643','666','669','672','674','676','681','688','691'):
            category = 'unnumbered'
        check(item['source']==source and item['category']==category,'wrong projection source')
        n = suffixes.get(name)
        # Generic transport lemmas have no supplied frame inputs.
        detached = name in ('triangle_cycle','side_motion','side_line_motion','bisector_motion','preserved_read',
                            'word_over','chart_word','word_projection','index_routes','band_cell_iff',
                            'section_column','section_scale','section_add','section_pull','section_return')
        check(n in proofs and (n in applied) != detached,'missing projection theorem '+name)
        fixed = set(applied.get(n,[[]])[0])
        props = [(i,v,h.split('.')[-1]) for i,(v,p,h,_) in enumerate(proofs[n]) if p]
        check([v for i,v,_ in props if i not in fixed]==left.split(),'changed projection domain '+name)
        def inputs(used):
            return ' '.join(v+':'+h for i,v,h in props if (i in fixed)==used) or '-'
        rows.append(dict(key=key, item_id=item['id'], source_kind=category, recovered_statement=claim,
                         convention=('finite section span' if key in ('303','304') else
                            'two-face scale test only' if key=='331' else
                            'algebraic chart response' if key in ('9','13','14') else
                            'algebraic curvature coefficients' if key in ('10','11','12','403','425','426','494','495','591','604','688') else
                            'algebraic radial identity' if key in ('15','371') else
                            'internal counts' if key in ('35','36','37','38','39','40','41') else
                            'internal origin stabilizer' if key in ('2','539','669') else
                            'chosen homogeneous lift' if key in ('42','43','45','314','315','316','446','447','508','509','510','511') else
                            'internal weights' if key in ('46','47','500') else
                            'cancellation on represented points' if key in ('44','48','612','621','666','691') else
                            'quadrance substitution only' if key in ('63','615','616') else
                            'signed three-point readings' if key in ('73','74','75','76','505','617') else
                            'diagonal congruence' if key in ('78','202') else
                            'rescaling represented lifts' if key in ('81','238') else
                            'cycles and outgoing products' if key in ('79','80','506','507') else
                            'signed carrier operators' if key in ('85','86','87','88','89','90','451','452','453','454',
                                                                  '516','517','518','519','619') else
                            'projector covariance only' if key=='94' else
                            'reversal of represented readings' if key in ('108','622') else
                            BAND_CONVENTIONS[name] if name in BAND_CONVENTIONS else
                            'positive diagonal normalization' if key in ('203','204','290','291','477','567','568','569','636') else
                            'normalized closed sums' if key=='206' else
                            'represented minors of order three' if key in ('207','674') else
                            'single base vector' if key in ('209','211','212','213','214','484','581','638') else
                            'three-column cofactor action' if key=='218' else
                            'side poles on the signed carrier' if key in ('219','221','222','224','584') else
                            'finite Hermitian action' if key in ('225','226','571') else
                            'finite closed walks' if key in ('228','478','572') else
                            'second Newton identity' if key in ('242','243','483','579') else
                            'normalized signed form entries' if key in ('247','479') else
                            'spokes at one base' if key=='249' else
                            'necessary conditions on triples' if key=='252' else
                            'ordered product on a triangle' if key=='253' else
                            'two-point and three-point tests' if key in ('259','260') else
                            'homogeneous diagonal signs' if key=='268' else
                            'compact residual on one pole' if key=='271' else
                            'pair bounds and diagonal domains' if key=='273' else
                            'normalized closed sums and order three minors' if key=='570' else
                            'three-point constant term' if key=='676' else
                            'normalization on each packet' if key=='681' else
                            'centered determinant' if key in ('234','480','575') else
                            'represented three-point packets' if key in ('233','235','237','239','481','576','643') else
                            'signed Gram specialization' if key=='240' else
                            'determinant only' if key=='577' else
                            'algebraic inputs only' if key in ('276','277') else
                            'slot corrected' if key=='135' else
                            'adjoint corrected' if key=='139' or name=='hp_scaled_mixed' else 'as stated'),
                         theorem=n, supplied=inputs(True), domain=inputs(False),
                         external_correspondence='not established'))
    return rows


def equality_groups(hist, source):
    """Group the historical proposition equalities by the exact printed type."""
    check(hist.keys() == source.keys(), 'historical statement coverage')
    groups = defaultdict(list)
    for name, r in hist.items():
        old = source[name]
        check(all(r[k] == old[k] for k in r.keys() & old.keys()), 'changed historical status')
        check(old['historical_statement'].strip(), 'missing historical statement')
        if r['type_finding'].startswith('prop_eq_'):
            groups[r['equality_group']].append(r)
    rows = []
    for key, members in sorted(groups.items()):
        names = [r['name'] for r in members]
        types = {source[n]['historical_statement'].partition(' : ')[2] for n in names}
        check(len(types)==1 and '' not in types, 'inconsistent printed type in '+key)
        count = Counter(r['indexed_iff'] for r in members)
        check(set(count) <= {'Proved','Pending'}, 'invalid historical equivalence status')
        rows.append(dict(group=key, occurrences=len(names), prior_iff_proved=count['Proved'],
                         prior_iff_pending=count['Pending'], literal_equality='open',
                         historical_type=types.pop(), names=' '.join(names)))
    check(len({r['historical_type'] for r in rows})==len(rows)==33 and
          sum(r['occurrences'] for r in rows)==153, 'changed equality groups')
    return rows


def premise_uses(proofs, applied):
    """All proposition binders in ledger order, retaining repeated occurrences."""
    for name,args in proofs.items():
        fixed = applied.get(name,[[]])[0]
        check(fixed==sorted(set(fixed)) and all(0<=i<len(args) for i in fixed),
              'invalid applied positions for '+name)
        for i,(variable,prop,head,_) in enumerate(args):
            if prop:
                yield head,name,i+1,variable,i in fixed


def premise_rows(proofs, applied):
    counts = defaultdict(Counter)
    users = defaultdict(set)
    remaining = defaultdict(set)
    for head,name,_,_,used in premise_uses(proofs,applied):
        counts[head][used] += 1
        users[head].add(name)
        if not used:
            remaining[head].add(name)
    return [dict(head=head, theorem_count=len(users[head]), occurrences=sum(counts[head].values()),
                 supplied=counts[head][True], remaining=counts[head][False],
                 theorems_with_remaining_inputs=len(remaining[head]))
            for head in sorted(counts,key=lambda h:(-counts[h][False],h))]


def assertion_rows(items, conditions, internal, proofs, applied):
    """One row per named manuscript assertion, including those with no comparison."""
    historical = defaultdict(Counter)
    for r in conditions:
        historical[r['key']][r['origin']] += 1
    projections = defaultdict(set)
    for r in internal:
        projections[r['key']].add(r['theorem'])
    rows = []
    for k,item in items.items():
        if item['category']!='assertion':
            continue
        names = sorted(projections[k])
        no_outer_props = 0
        full = 0
        for n in names:
            given = set(applied.get(n,[[]])[0])
            no_outer_props += all(not arg[1] or i in given for i,arg in enumerate(proofs[n]))
            full += len(given)==len(proofs[n])
        rows.append(dict(key=k, source=item['source'], lines=item['lines'], title=item['title'],
            item_id=item['id'], historical_conditions=sum(historical[k].values()),
            inherited=historical[k]['inherited'], explicit=historical[k]['explicit'],
            retained_assumptions=historical[k]['retained_assumptions'],
            retained_external_inputs=historical[k]['retained_external_inputs'],
            source_definition_dependencies=historical[k]['source_definition_dependencies'],
            internal_comparisons=len(names), no_remaining_outer_propositions=no_outer_props,
            no_remaining_outer_arguments=full, theorem_names=' '.join(names) or '-',
            exact_source_status=item['new_exact_source_status']))
    check(len(rows)==198 and len({r['key'] for r in rows})==198, 'named assertion inventory')
    return rows


def inventory(data, ledger):
    kinds, proofs, applied, sha = ledger
    items = keyed(data['source-items'], 'key')
    hist = keyed(data['history-coverage'], 'name')
    suppliers = keyed(data['source-suppliers'], 'key')
    conditions = data['source-conditions']
    links = data['source-links']
    check((len(items),len(hist),len(suppliers),len(conditions),len(links)) ==
          (735,7343,115,897,931), 'source population changed')
    condition_counts = Counter(r['key'] for r in conditions)
    refs = defaultdict(list)
    for r in links:
        refs[r['key']].append(r['declaration'])
    check((set(refs) | set(condition_counts)) <= set(items), 'orphan source reference')
    check(all(int(r['condition_rows'])==condition_counts[k] and
              int(r['distinct_names'])==len(set(refs[k])) for k,r in items.items()), 'source join')
    def info(name):
        args = proofs.get(name, [])
        fixed = applied.get(name, [[],[],[]])[0]
        return {'current_kind':kinds.get(name,'absent'),
                'current_prop_inputs':sum(a[1] for a in args) if name in proofs else '-',
                'current_remaining_prop_inputs':sum(a[1] and i not in fixed
                    for i,a in enumerate(args)) if name in proofs else '-'}
    candidates = {}
    for name,r in hist.items():
        keys = r['signed_suppliers'].split() if r['signed_suppliers']!='-' else []
        check(set(keys)<=set(suppliers), 'unknown proposed supplier')
        candidates[name] = {k for k in keys if suppliers[k]['qualified_name'] in kinds}
    def present(names):
        return ' '.join(sorted({key for n in names for key in candidates.get(n,())})) or '-'
    internal = projection_rows(items,proofs,applied)
    groups = equality_groups(hist, keyed(data['source-statements'],'name'))
    claims = assertion_rows(items,conditions,internal,proofs,applied)
    premises = premise_rows(proofs,applied)
    reports = {
        'claims.tsv': output(claims),
        'premises.tsv': output(premises),
        'equalities.tsv': output(groups),
        'internal.tsv': output(internal),
        'historical.tsv': output([dict(r, **info(n), current_candidate_keys=present([n]))
                                   for n,r in hist.items()]),
        'suppliers.tsv': output([dict(r, **info(r['qualified_name'])) for r in suppliers.values()]),
        'items.tsv': output([dict(r, current_name_hits=len(set(refs[k]) & kinds.keys()),
                             current_candidate_keys=present(refs[k])) for k,r in items.items()]),
        'links.tsv': output([dict(r, **info(r['declaration']),
                             current_candidate_keys=present([r['declaration']])) for r in links]),
        'conditions.tsv': output([dict(r, item_id=items[r['key']]['id']) for r in conditions])}
    opened = {n for n,r in hist.items() if r['open_comparison']=='True'}
    summary = {'source_archive_sha256':HISTORY, 'current_ledger_sha256':sha,
        'historical_statements':len(data['source-statements']),
        'distinct_printed_equality_types':len(groups),
        'historical_iff_tests':Counter(r['indexed_iff'] for r in hist.values()
                                       if r['type_finding'].startswith('prop_eq_')),
        'historical_names':len(hist),'historical_theorem_name_hits':len(hist.keys() & proofs.keys()),
        'prior_open_comparisons':len(opened),'prior_open_name_hits':len(opened & proofs.keys()),
        'prior_open_breakdown':Counter(hist[n]['type_finding'] for n in opened),
        'unmapped_named_assertions':sum(not c['internal_comparisons'] for c in claims),
        'outer_premise_heads':len(premises),
        'outer_premise_occurrences':sum(p['occurrences'] for p in premises),
        'outer_premises_supplied':sum(p['supplied'] for p in premises),
        'outer_premises_remaining':sum(p['remaining'] for p in premises),
        'source_items':Counter(r['category'] for r in items.values()),
        'conditions':Counter(r['origin'] for r in conditions),
        'reference_names':len({r['declaration'] for r in links}),
        'direct_reference_name_hits':len({r['declaration'] for r in links} & kinds.keys()),
        'suppliers':Counter(kinds.get(r['qualified_name'],'absent') for r in suppliers.values()),
        'items_with_supplier_names':sum(present(refs[k])!='-' for k in items),
        'internal_projection_items':len({r['key'] for r in internal}),
        'internal_projection_rows':len(internal),
        'internal_projection_kinds':Counter({kind:len({r['key'] for r in internal if r['source_kind']==kind})
             for kind in ('definition','assertion','unnumbered')}),
        'internal_projection_sources':Counter({src:len({r['key'] for r in internal if r['item_id'].startswith(src+':')})
             for src in ('FPL','CDI')}),
        'assessment':'The internal comparisons state their domains. No legacy proof status is transferred.'}
    reports['totals.json'] = json.dumps(summary,sort_keys=True,indent=2)+'\n'
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compare-original',type=Path,help='read earlier project indexes and check pinned inputs')
    parser.add_argument('--refresh',action='store_true',help='write only the comparison files in scope/')
    args = parser.parse_args()
    reports = inventory(history(args.compare_original), current(ROOT / 'verification'))
    for name, text in reports.items():
        if args.refresh:
            (HERE / name).write_text(text)
        check((HERE / name).read_text()==text, 'different '+name)
    print('Verified historical comparison and condition index.')


if __name__=='__main__':
    main()
