#!/usr/bin/env python3
"""Build the readable full-selection audit; preserve earlier review artifacts."""
from pathlib import Path
import hashlib
import io
import json
import zipfile
from html import escape

from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_LEFT
from reportlab.platypus import SimpleDocTemplate, Paragraph, Spacer, PageBreak, Table, TableStyle, KeepTogether
from pypdf import PdfReader, PdfWriter

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
OUT = ROOT / 'output/pdf/drk-full-selection-audit.pdf'
FONT = Path('/Users/socrates/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/libreoffice-headless/libreoffice/LibreOfficeDev.app/Contents/Resources/fonts/truetype')
pdfmetrics.registerFont(TTFont('DV', str(FONT / 'DejaVuSans.ttf')))
pdfmetrics.registerFont(TTFont('DVB', str(FONT / 'DejaVuSans-Bold.ttf')))
pdfmetrics.registerFontFamily('DV', normal='DV', bold='DVB', italic='DV', boldItalic='DVB')
NAVY = colors.HexColor('#16324b')
TEAL = colors.HexColor('#006c73')
GRAY = colors.HexColor('#52616d')
STYLES = {
    'title': ParagraphStyle('title', fontName='DVB', fontSize=22, leading=28, textColor=NAVY, spaceAfter=16),
    'head': ParagraphStyle('head', fontName='DVB', fontSize=15, leading=20, textColor=NAVY, spaceAfter=13),
    'sub': ParagraphStyle('sub', fontName='DVB', fontSize=10.3, leading=15, textColor=TEAL, spaceBefore=9, spaceAfter=5),
    'body': ParagraphStyle('body', fontName='DV', fontSize=9.4, leading=14.2, spaceAfter=8),
    'small': ParagraphStyle('small', fontName='DV', fontSize=7.9, leading=11.5, textColor=GRAY, spaceAfter=6),
    'math': ParagraphStyle('math', fontName='DV', fontSize=10.1, leading=16, textColor=NAVY, spaceAfter=7),
    'cell': ParagraphStyle('cell', fontName='DV', fontSize=8.3, leading=12),
}
story = []
formulas = []
pages = []

def p(text, style='body'):
    return Paragraph(text, STYLES[style])

def add(text, style='body'):
    story.append(p(text, style))

def page(title):
    if pages:
        story.append(PageBreak())
    pages.append(title)
    add(title, 'title' if len(pages) == 1 else 'head')

def section(title, text):
    add(title, 'sub')
    add(text)

def fol(label, formula, english, source, status='PROVED IMPLICATION'):
    formulas.append(label)
    story.append(KeepTogether([
        p(f'{label} · {status}', 'sub'),
        p(escape(formula).replace('\n', '<br/>'), 'math'),
        p('<b>English.</b> ' + english),
        p(escape(source), 'small'),
    ]))

def table(headers, rows, widths):
    data = [[p(escape(x), 'cell') for x in headers]]
    data += [[p(x, 'cell') for x in row] for row in rows]
    t = Table(data, colWidths=widths, hAlign='LEFT')
    t.setStyle(TableStyle([
        ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#e6eef2')),
        ('VALIGN', (0, 0), (-1, -1), 'TOP'),
        ('LEFTPADDING', (0, 0), (-1, -1), 7),
        ('RIGHTPADDING', (0, 0), (-1, -1), 7),
        ('TOPPADDING', (0, 0), (-1, -1), 7),
        ('BOTTOMPADDING', (0, 0), (-1, -1), 7),
        ('LINEBELOW', (0, 0), (-1, 0), .7, colors.HexColor('#b3c4cd')),
        ('LINEBELOW', (0, 1), (-1, -1), .3, colors.HexColor('#dce4e8')),
    ]))
    story.append(t)

page('DRK / FPL\nFull selection audit')
add('3 October 2026 · v2 · Baseline commit ff0cad6', 'sub')
add('<b>Result:</b> several apparent assumptions can be removed by connecting existing proofs. A new commutator route proves a dimension bound without horizontal covariance or C7. The universal theorem that the full DRK datum selects CH² is still unproved.')
add('This audit reviews the active Lean development, the separately checked selection routes, their source arguments, and the relevant older bridges. It preserves the earlier routes and review PDFs. New connections are additional modules; no frozen manuscript is revised.')
section('The strongest new argument', 'Compute one tangent commutator. Exact determinant return supplies trace balance. Balance removes its scalar term, leaving an image contained in the span of its two generating vectors. The existing nonzero quadratic return makes the same operator surjective. The complex carrier has dimension at most two; trace balance excludes dimension one. A nonzero carrier therefore has dimension two.')
section('What remains a calculation', 'The actual admitted DRK action must be shown to have that same determinant multiplier and that same commutator generator. Those are identities to establish from the construction, not new selection axioms. The current interface does not define them, and deduplicating symbols cannot make distinct actions equal.')
section('What this audit does not conclude', 'The dense four-dimensional matrix on page 7 is an independence test for a reduced collection of matrix conditions. It is not a counterexample to the full DRK datum. Conversely, a verified CH² candidate calculation is not by itself a uniqueness or existence theorem for the complete joint datum.')
table(['Label', 'Meaning in this review'], [
    ['PROVED', 'Lean has checked the stated result from the displayed hypotheses.'],
    ['CONNECTED', 'An existing result supplies an input of another theorem for the same objects.'],
    ['CONSTRUCTION IDENTITY', 'The actual action or realization still has to be calculated and identified.'],
    ['OPTIONAL ROUTE', 'A sufficient route, diagnostic or downstream result; not a mandatory DRK clause.'],
], [112, 388])
add('Reading order: corrected datum (2), input ledger (3), recursion (4), boundary route (5), trace (6), diagnostic (7), commutator proof (8), closure plan (9), coverage and validation (10).', 'small')

page('1. Keep one kernel and one actual state update')
add('Use K for the maintained object. Write k(z,w) = eval(K,z,w) and k_z for its section in a specified realization. These are readouts of K, not independently chosen kernels. Write F(Σ) for the actual produced state. A coordinate matrix U and its generator Q describe that same update only after the relevant action identity is proved.')
fol('D.1', '∀Σ, Adm(Σ) ⇒ ∃Σ′, T_K(Σ) = (K, Σ′) ∧ Adm(Σ′).', 'Every admitted state returns the very same kernel and an admitted successor. This does not assert Σ′ = Σ or Σ′ ≠ Σ.', 'DistinguishedReproducingKernel/Closure; History.produced_transition', 'DATUM / PROVED STRUCTURAL CONSEQUENCE')
fol('D.2', '∀Σ, Adm(Σ) ⇒ K ⊊ Σ ∧ (∃Σ₋, Adm(Σ₋) ∧ T_K(Σ₋) = (K,Σ)).', 'The state properly carries the kernel and has an admitted predecessor. Proper carriage is stronger than allowing a state that consists only of K.', 'ClosureProposal.properlyCarries; AdmittedDomain; ReproductiveBranch', 'DATUM AS ENCODED')
fol('D.3', '∀Σ,m, Adm(Σ) ⇒ kernelIn(Fᵐ(Σ)) = K.', 'The kernel remains the same inside every actual successor. Any fixed readout of that carried kernel remains the same as well.', 'KernelCarriage.orbit_kernelIn', 'PROVED')
section('Where variable compression is valid', 'Replace a fresh metric or measure by its already-defined readout of K; replace an arbitrary successor by the state component of the actual action; replace a duplicated nonzero evaluation witness by the datum’s K ≠ 0 in the canonical scalar-kernel constructor. These connections remove hypotheses rather than rename them.')
section('Where equality still needs proof', 'KernelCarriage records the carried kernel and its equality under return. Its symmetry statement concerns that internal evaluated kernel. It does not identify an arbitrary state-dependent Q with the derivative of T_K, nor equate every whole-state symmetry with commutation by Q. The full co-determination intended by the manuscript is not yet constructed by the structural ClosureProposal interface.')
add('Here ⊊ denotes the realization-specific proper-carriage predicate, not literal set membership between arbitrary Lean types. Logical statements quantify over the displayed carriers and use defined predicates such as Adm and ExactReturn. They are readable typed logical statements, not a re-encoding of all analysis into primitive first-order set theory.', 'small')

page('2. Inputs that can be supplied or removed')
table(['Input formerly supplied', 'Supplier / current status'], [
    ['Well-defined actual return', 'Already follows from the closed admitted-domain/branch formulation. No independent wellDefined selection postulate is needed.'],
    ['Derivative of the successor; local metric preservation', '<b>CONNECTED.</b> ClosureConnections.local_geometry_of_actual_gram uses the verified local linear action and the same kernel’s Gram-return formula. The joint recursive wrapper now supplies hdiff and hmetric.'],
    ['A nonzero evaluated kernel section', '<b>CONNECTED.</b> Nonzero K implies a nonzero scalar evaluation; the canonical RKHS constructor supplies a nonzero phase tangent. Positivity and admission of the actual phase curve are still explicit.'],
    ['Property asserted at every recursive stage', '<b>CONNECTED when preserved.</b> Prove it at the initial state and prove successor preservation. Kernel-defined readouts are already preserved. Arbitrary state-dependent response maps are not automatically kernel readouts.'],
    ['Determinant one at every successor', '<b>CONNECTED.</b> Exact actual output plus its computed determinant multiplier gives det U = 1 by cancellation. The branch supplies admission at later stages.'],
    ['Boundary dimension n - 1; equality of two complex actions', '<b>CONNECTED.</b> Canonical orthogonal-complement dimension is computed. Equal underlying real dimension gives the same complex dimension for the return-generated action; equality of actions is unnecessary.'],
    ['Generator stability of an absorber', '<b>CONNECTED when b ≠ 0.</b> Stability under T = aI + bQ gives Q-stability. The actual return-stability/channel statement still needs its source.'],
    ['Generated algebra dimension and Euler period', '<b>Already derived by the newer scalar route.</b> ConjunctiveReturn derives the negative quadratic, algebra dimension and period. The older QuadraticReturn hypotheses are not required on that route.'],
    ['Surjectivity; covering inputs; metric and fixed measure', '<b>Already supplied on the geometric realization route.</b> Predecessors supply surjectivity; the identified scalar action supplies the covering. Kernel-defined metric and a prescribed weighted-Hausdorff measure are maintained recursively. This does not construct every intended reproducing measure or classify solutions.'],
], [147, 353])
add('The remaining local action, joint response and Gram identities are not claimed to follow merely from introducing the corresponding structures. Structure fields and theorem arguments still count as assumptions until their constructors are proved.', 'small')

page('3. What recursion and contradiction actually supply')
fol('R.1', '[Adm(Σ₀) ∧ R(Σ₀) ∧ ∀Σ, Adm(Σ) ∧ R(Σ) ⇒ R(F(Σ))]\n⇒ ∀m ∈ ℕ, R(Fᵐ(Σ₀)).', 'Induction removes a repeated hypothesis once the same actual successor preserves it. It does not generate the preservation law.', 'ClosureConnections.orbit_property_of_step', 'PROVED')
fol('R.2', 'Rₘ₊ₙ(Σ) = Rₘ(Fⁿ(Σ)) ∘ Rₙ(Σ).', 'R denotes the recursively defined response transport. Its cocycle identity needs no independent admission or differentiability hypotheses. Derivatives of actual admitted curves are separately connected to a verified linear action; R is not silently substituted for a derivative of an iterate.', 'ClosureConnections.transport_cocycle; admitted_orbit_curve_of_linear_action', 'PROVED FOR DEFINED TRANSPORT')
fol('R.3', '[T_K(Fᵐ(Σ)) = (cK,Σ′) ∧ c ≠ 1] ⇒ ¬Adm(Σ).', 'One computed defective actual return, even at a later step, excludes initial admission. Exact closure would preserve admission to that step and return K there, contradicting K ≠ 0.', 'DeterminantConnections.future_computed_output_excludes_admission', 'PROVED FOR c = det U')
fol('R.4', '[T² - 2aT + I = 0 ∧ T(A) ⊆ B ⊆ A] ⇒ A = B.', 'The original C7 contradiction already uses two recursive steps: x = 2aTx - T²x. Both return terms lie in B, so every x in A lies in B. Finite dimensionality is unnecessary.', 'JointResponse / Exhaustion skew two-term inverse identity', 'PROVED ROUTE')
section('Which recursion inputs remain meaningful', 'The current dH, dV, dJoint and state-dependent Q are supplied maps. A transported nonzero whole-state variation can be annihilated by dV or dJoint. To remove every-stage phase and identification inputs, calculate how these maps intertwine with the actual successor, or define them as the relevant invariant kernel readouts and prove that definition agrees with evaluation.')
section('Why changing proof style is not a new premise', 'A contradiction proves A from ¬A only when the contradictory consequence is already established. Existing equivalences between future detection and cyclicity, or between primitive single-channel evaluation and C7, cannot serve as independent derivations of their own right-hand sides. An induction, contrapositive or contradiction may organize the same evidence; it cannot supply an absent construction identity.')

page('4. The C7 route is tighter after the audit')
fol('B.1', '[T = aI + bQ ∧ b ≠ 0 ∧ T(A) ⊆ A] ⇒ Q(A) ⊆ A.', 'Generator preservation follows algebraically from preservation by the actual nontrivial two-term return. It need not be requested separately.', 'BoundaryConnections.generator_preserves_of_return_preserves', 'CONNECTED')
fol('B.2', 'E∂ = (ℂz)⊥ ⊆ ℂⁿ, z ≠ 0 ⇒ dimℂ E∂ = n - 1.', 'The horizontal dimension is now calculated from the canonical boundary definition, rather than supplied as a number.', 'BoundaryConnections.horizontal_eq_orthogonal; horizontal_center_finrank', 'PROVED')
fol('B.3', '[two complex actions extending the same real action on E∂] ⇒\ndimℂ(original E∂) = dimℂ(return-generated E∂).', 'The dimension comparison does not require the two complex actions to be equal. Each has twice its complex dimension as its real dimension.', 'BoundaryConnections.generated_boundary_finrank', 'CONNECTED UNDER ITS MODULE STRUCTURES')
fol('B.4', '[scalar conclusions ∧ Q-stable canonical boundary ∧ nonzero seed in E∂\n∧ nonzero basepoint ∧ C7] ⇒ n - 1 = 1 ⇒ n = 2.', 'C7 and the established Euler-generated complex structure now reach the canonical n = 2 count without an independent count hypothesis or equality of complex structures. C7 alone is not the whole antecedent.', 'BoundaryConnections.dimension_two_of_generated_canonical_c7', 'PROVED IMPLICATION')
section('Where the original contradiction is already complete', 'Given actual return containment in the specified absorber, the two-step inverse identity proves boundary exhaustion. BoundaryConnections.dimension_two_of_canonical_return now combines that proof with the computed geometric count; it requests no separate generator-stability input.')
section('Where an identification still matters on this route', 'Defining the absorber as the evaluated image T(A) constructs an absorber and proves A = T(A). It does not prove that this image is the primitive geometric line. The existing single-channel-evaluation equivalence is useful as a diagnostic, but assuming its left side would reintroduce C7. This issue belongs to the exhaustion route; the new commutator dimension proof does not use it.')
add('Additional content retained in Σ′ is permitted throughout. Neither this review nor the new route requires every whole-state direction to be a primitive boundary direction.', 'small')
add('Source audit: the frozen FPL paper (§3, Primitive Absorber Line / No External Multiplicity; §7, Boundary Response Exhaustion) argues from intrinsic generation to a unique primitive channel. The missing formal step is the construction that enforces this channel restriction. A single produced whole state can contain several components, so uniqueness of the output state alone is not that rank argument.', 'small')

page('5. Connect exact return to the trace carefully')
fol('T.1', '[K ≠ 0 ∧ T_K(Σ) = (K,Σ₁) ∧ T_K(Σ) = (cK,Σ₂)] ⇒ c = 1.', 'The actual kernel output cannot acquire a scalar other than 1. The whole-state outputs need not equal the input state.', 'DeterminantConnections.scalar_one_of_exact_output', 'PROVED')
fol('T.2', '[∀t near 0, Adm(γ(t)) ∧ T_K(γ(t)) = (det U(t)K,Σ′(t))]\n⇒ ∀t near 0, det U(t) = 1.', 'If the calculated multiplier of the same actual action is det U, exact closure supplies determinant one. It is not an additional flow assumption.', 'DeterminantConnections.determinant_one_of_admitted_output', 'CONNECTED GIVEN ACTUAL OUTPUT FORMULA')
fol('T.3', '[U(0) = I ∧ U′(0) = Q ∧ det U(t) = 1 near 0] ⇒ tr Q = 0.', 'Jacobi’s derivative formula gives trace balance for a full coupled matrix. No horizontal sign-flip, swap or diagonal-generator premise is used.', 'TraceReturn.trace_zero_of_determinant_one', 'PROVED')
section('An identity to calculate, not an independent determinant postulate', 'The remaining question is what multiplies K in the actual evaluation. If it is det U, the preceding cancellation closes the determinant input. If it is det U · conjugate(det U), exactness instead fixes |det U|² and gives only Re(tr Q) = 0 at the identity. The source’s conjugate-paired kernel transformation law cannot silently be replaced by the unpaired formula.')
section('Keep the determinant’s carrier explicit', 'The ambient stabilizer block H(A) = diag(A,-tr A) has trace zero for every A. Its tangent action is Q = A + tr(A)I and has trace (n+1)tr A. Ambient determinant one therefore does not alone establish tangent trace zero. Likewise, the joint-volume equation det U₃ det U₂ = 1 does not assert that both factors equal one separately.')
section('Discrete cycles are not local flow balance', 'Exact integer iterates do not establish det U(t) = 1 for all nearby real t. The local admitted curve and its actual evaluation must be used for the derivative argument. The new algebraic cancellation itself requires no differentiability; differentiation enters only in the trace step.')

page('6. A diagnostic that eliminates a false shortcut')
add('The following coupled 4 × 4 matrix is now checked in Lean. It has nonzero entries in every off-diagonal position. It tests the reduced algebraic conditions; it is not asserted to realize the complete DRK datum.')
add('Q = (i / 45) M, where', 'math')
table(['35', '-20', '-12', '-16'], [
    ['-20', '5', '-24', '-32'], ['-12', '-24', '-27', '24'], ['-16', '-32', '24', '-13']
], [125,125,125,125])
fol('X.1', 'Q† = -Q,   Q² = -I₄,   tr Q = 0,\n∀t ∈ ℝ, det(cos(t)I₄ + sin(t)Q) = 1.', 'A skew generator can have a nonzero Euler quadratic, exact determinant-one flow and dense coupling in complex dimension four. Consequently that reduced conjunction alone does not select two.', 'checks/DenseCouplingChecks.lean: six theorem reports', 'PROVED DIAGNOSTIC')
fol('X.2', '[Q² = -I ∧ tr Q = 0] ⇒ P₊² = P₊ ∧ dimℂ E = 2 dimℂ(range P₊),\nwhere P₊ = (I - iQ)/2.', 'Trace balance equates the multiplicities of the two Euler eigenspaces. It forces an even dimension, not a single copy of each. Proving rank P₊ = 1 would select two.', 'checks/SpectralMultiplicityChecks.lean: four theorem reports', 'PROVED IN ITS FINITE-DIMENSIONAL SETTING')
section('Why off-diagonal coupling does not replace covariance', 'The old horizontal sign-flip covariance premise forces off-diagonal generator entries to vanish in those coordinates. Dense coupling in the same coordinates cannot prove that premise. Conversely, being diagonal in an eigenbasis does not say that K is the entire state; carriage requires the actual K-to-Σ realization, not a choice of matrix coordinates.')
section('Why copies cannot simply be counted away', 'The algebra generated by Q can be two-dimensional over ℝ while its representation has repeated positive and negative phase blocks. A real section-phase line is not automatically a rank-one complex eigenspace. The new single-commutator calculation provides a different, explicit image bound, rather than adding minimality or covariance as an input.')

page('7. A shorter selection proof for a computed commutator')
add('For u,v ∈ ℂⁿ define A = uv† - vu†. Let X(u) be the off-diagonal tangent displacement and H(A) = diag(A,-tr A). For this candidate define Q as the induced tangent action of the commutator. The following identities are Lean theorems in CommutatorSelection; identification with the actual DRK generator remains explicit.')
fol('C.1', '∀u,v,x, [X(u),X(v)] = H(A),\n[H(A),X(x)]₍tangent₎ = Qx,   Q = A + tr(A)I.', 'The commutators are calculated in arbitrary dimension. The distinguished-line contribution is retained in the tangent action.', 'displacement_commutator; stabilizer_tangent_action; double_commutator_tangent', 'PROVED')
fol('C.2', 'tr Q = (n + 1)tr A;   tr Q = 0 ⇒ Q = A.', 'Trace balance removes the scalar term of this specific computed tangent generator.', 'tangent_trace; balanced_generator_eq_pairBlock', 'PROVED')
fol('C.3', '∀x, Ax = ⟨v,x⟩u - ⟨u,x⟩v ⇒ image A ⊆ spanℂ{u,v}.', 'The two-vector image bound is a result of the formula. No single-channel or rank hypothesis is supplied.', 'pairBlock_mulVec; pairBlock_image_mem', 'PROVED')
fol('C.4', '[Q² = cI ∧ c ≠ 0] ⇒ Q is surjective;\n[tr Q = 0 ∧ Q² = cI ∧ c ≠ 0] ⇒ n ≤ 2.', 'The inverse is c⁻¹Q. Since this operator is surjective and has at most a two-dimensional image, the carrier has dimension at most two. In dimension one, trace zero would make Q zero, contradicting the same quadratic.', 'pair_span_eq_top; dimension_le_two; ReturnConstructionConnections.dimension_two_of_positive_commutator', 'PROVED')
fol('C.5', '[n ≥ 1 ∧ ScalarConclusions(q) ∧ ρ(q) = Q\n∧ (∀t near 0, Adm(γ(t)) ∧\nT_K(γ(t)) = (det(ρ(exp(tq)))K, Σ′(t)))] ⇒ n = 2.', 'Here q is the existing operator and ρ its matrix representation. For an admitted parameter family, the scalar conclusions supply the quadratic, frequency, initial value and derivative of this flow. Exact output supplies trace balance. The equality ρ(q) = Q identifies the represented generator with the calculated commutator.', 'ReturnConstructionConnections.dimension_two_of_actual_represented_return', 'CONNECTED CONDITIONAL SELECTION')

page('8. What is left to establish, and the best next calculation')
section('The existing return now supplies the flow as well', 'ReturnConstructionConnections defines U(t) = ρ(exp(tq)) in the same generated algebra. Existing ScalarConclusions supply its Euler formula, frequency and nonzero quadratic; U(0) = I and U′(0) = ρ(q) are proved. The final dimension theorem has no separately supplied flow, derivative, trace, frequency, covariance or C7. The balanced CH² matrix diag(i,-i) is also one explicit commutator: u = (1,1), v = (-i/2,i/2).')
table(['Remaining item', 'What would close it'], [
    ['Actual kernel multiplier', 'Calculate T_K on the admitted variation and identify whether its kernel component is det U · K, a paired determinant, or a different invariant. Do not adjust the measure or normalize the scalar after evaluation.'],
    ['Actual generated tangent action', 'Derive the same Q from the whole-state coupling. Prove it is the single tangent commutator calculated on page 8, or prove another construction-based image bound. General Lie algebra membership or a sum of commutators does not provide that bound.'],
    ['Actual mixed two-term return', 'Use the same admitted nontrivial return to supply the already proved scalar conclusions. A later quarter return cannot circularly establish the initial mixed-return hypothesis. Generic exponential exactness alone is weaker.'],
    ['Realization and candidate coverage', 'Compute ρ on the actual geometric carrier being counted; an arbitrary two-dimensional representation only selects its own matrix size. Establish coverage of the candidate class. A complex response algebra alone does not classify all geometric families.'],
    ['Existence of the survivor', 'Assemble the admitted CH² state/operator/metric/measure construction, including proper carriage and predecessors. Candidate kernel and commutator calculations alone do not instantiate the complete datum.'],
], [132,368])
section('First calculation to prioritize', 'Calculate the actual coupled evaluation and both outputs of T_K, including the kernel multiplier. Differentiate that very output and test whether its generator has the single-commutator form on page 8. This tests both construction identities using the same Σ and K. If the generator is a sum of pair brackets, calculate its image directly before claiming a rank bound.')
section('An existing mismatch to resolve explicitly', 'CH2LieCommutators identifies the canonical geometric phase action with iI₂. CH2BalancedReturn instead uses diag(i,-i). Their traces and determinant evolution differ, although both exponentiate to -I₂ at t = π. Both calculations can be correct in their stated roles. Their roles in the reproductive construction must be connected, not collapsed by renaming variables.')

page('9. Coverage, verification and review order')
add('The audit covered 38 substantive pre-audit Lean modules and two umbrella import modules. Thirty-six substantive modules were in the Drk import closure; ContrapositiveSelection and ReturnSupplierBridge were separately checked companions. Five new modules and seven focused check files add the connections, commutator calculation and diagnostic controls.')
table(['Area', 'Modules reviewed'], [
    ['Datum and recursion', 'Closure, History, KernelCarriage, WholeStateResponse, ReturnBalance, RecursiveResponse, ProducedResponse'],
    ['Kernel and return realization', 'Analytic, KernelRealization, KernelRepresentation, FixedMeasure, KernelTransport, ReturnInvariant, PhaseResponse'],
    ['Scalar / Euler', 'ConjunctiveReturn, QuadraticReturn, QuadraticEuler, MetricReturn, ScalarResponse'],
    ['Selection and exhaustion', 'Exhaustion, JointResponse, C7Euler, RecursiveJoint, ContrapositiveSelection, ReturnSupplierBridge, TraceReturn'],
    ['Candidate calculations', 'KernelBoundaryResponse, CH2LieCommutators, CH2BalancedReturn, BoundaryTest'],
    ['Geometry downstream', 'GeometricReturn, KernelGeometryCover, KernelGeometryBridge, KernelGeometryMeasure'],
    ['Diagnostic controls', 'BallNormalization, PointMeasureObstruction, SectionRecursion, ResponseGap'],
], [127,373])
section('Older bridges checked for hidden suppliers', 'Parent Channels.ExactClosureAbsorberData stores a dimension/absorber relation; v2-claude’s dimension theorem supplies C7 as an input; its generated seed orbit is not full horizontal exhaustion. Algebraic Stage4 provenance and parent SelectedCH2Branch already encode a selected branch. None supplies unconditional selection merely by import. These older sources were inspected, not changed.')
record_path = HERE / 'verification.json'
if record_path.exists():
    record = json.loads(record_path.read_text())
    assert record['passed'], 'Do not publish a failed verification record'
    for name, digest in record['source_hashes'].items():
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
    section('Validation', record['summary'])
else:
    section('Validation', 'Draft layout only. Final proof-validation record has not yet been attached; do not distribute this draft as the completed audit.')
add('Source locators are module/declaration names under Drk/Papers. Kernel/datum modules are in DistinguishedReproducingKernel; selection modules are in NoFreeParameters. The companion verification.json records exact hashes, check counts and logs. Original selection routes and earlier review PDFs are preserved.', 'small')
add('<b>Suggested step-by-step review:</b> approve the object identifications on page 2; inspect the removed-input ledger on page 3; then examine the actual multiplier and actual commutator calculations required on pages 6 and 9. These decide whether the new conditional theorem closes the intended construction.', 'small')

def footer(canvas, doc):
    canvas.saveState()
    canvas.setStrokeColor(colors.HexColor('#d1dee5'))
    canvas.line(48, 43, 548, 43)
    canvas.setFont('DV', 7.5)
    canvas.setFillColor(GRAY)
    canvas.drawString(48, 29, 'DRK / FPL v2  ·  Full selection audit  ·  3 October 2026')
    canvas.drawRightString(548, 29, str(doc.page))
    canvas.restoreState()

OUT.parent.mkdir(parents=True, exist_ok=True)
doc = SimpleDocTemplate(str(OUT), pagesize=(596,842), rightMargin=48, leftMargin=48,
                        topMargin=43, bottomMargin=56,
                        title='DRK / FPL: full selection audit', author='DRK / FPL v2 review')
doc.build(story, onFirstPage=footer, onLaterPages=footer)
if record_path.exists():
    writer = PdfWriter()
    writer.clone_document_from_reader(PdfReader(OUT))
    writer.add_attachment('verification.json', record_path.read_bytes())
    archive = io.BytesIO()
    with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED) as bundle:
        for name in record['source_hashes']:
            bundle.write(ROOT / name, name)
        bundle.write(HERE / 'make-check.log', 'verification-logs/make-check.log')
        bundle.write(Path(__file__), 'build_review.py')
    writer.add_attachment('selection-audit-sources.zip', archive.getvalue())
    temporary = OUT.with_suffix('.with-sources.pdf')
    with temporary.open('wb') as stream:
        writer.write(stream)
    temporary.replace(OUT)
reader = PdfReader(OUT)
all_text = '\n'.join(x.extract_text() for x in reader.pages)
for label in formulas:
    assert all_text.count(label + ' ·') == 1, label
assert all_text.count('English.') == len(formulas)
result = {'path': str(OUT.relative_to(ROOT)), 'pages':len(reader.pages),
          'logical_english_pairs':len(formulas), 'planned_sections':len(pages),
          'attachments':list(reader.attachments),
          'sha256':hashlib.sha256(OUT.read_bytes()).hexdigest(),
          'visual_review':'Pending final-file rendering and visual inspection.'}
(HERE / 'pdf-verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
