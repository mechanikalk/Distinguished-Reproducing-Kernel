from pathlib import Path

D = Path(__file__).resolve().parent
S = D.parent / 'scalar-reconstruction'
old = (S / 'NativeJointOperatorScalarsCore.lean').read_text()
body = old[old.index('/-- Generated operator words'):old.index('\nend ScalarWord')]
body = body.replace('ScalarWord', 'Word').replace('G J', 'G J H')
body = body.replace('| zero | one | imag', '| zero | one | imag | half')
body = body.replace('(J : QuarterTurn G)', '(J : QuarterTurn G) (H : Halving G J)')
body = body.replace('| .imag, x => J.act x', '| .imag, x => J.act x\n  | .half, x => H.act x')
body = body.replace('| imag => exact J.additive', '| imag => exact J.additive\n  | half => exact H.additive')
body = body.replace('| imag => rfl', '| imag => rfl\n  | half => exact H.commutes_turn x')
start = body.index('theorem act_commute')
body = body[:start] + '''theorem commutes_halving (a : Word) (x : Point) :
    H.act (act G J H a x) = act G J H a (H.act x) := by
  induction a generalizing x with
  | zero => exact G.additive_zero H.additive
  | one => rfl
  | imag => exact (H.commutes_turn x).symm
  | half => rfl
  | neg a ih => exact (G.additive_neg H.additive _).trans (congrArg G.neg (ih x))
  | add a b ha hb => exact (H.additive _ _).trans (congrArgTwo G.add (ha x) (hb x))
  | mul a b ha hb => exact (ha _).trans (congrArg (act G J H a) (hb x))

''' + body[start:]
body = body.replace('| imag => exact commutes_turn G J H b x', '| imag => exact commutes_turn G J H b x\n  | half => exact commutes_halving G J H b x')
body += '''

theorem two_mul_half : Equivalent G J H (.mul (.add .one .one) .half) .one := H.doubles

theorem half_mul_two : Equivalent G J H (.mul .half (.add .one .one)) .one := by
  intro x
  exact (H.additive x x).trans (H.doubles x)

def embed : ScalarWord → Word
  | .zero => .zero
  | .one => .one
  | .imag => .imag
  | .neg a => .neg (embed a)
  | .add a b => .add (embed a) (embed b)
  | .mul a b => .mul (embed a) (embed b)

theorem embed_action (a : ScalarWord) (x : Point) :
    act G J H (embed a) x = ScalarWord.act G J a x := by
  induction a generalizing x with
  | zero => rfl
  | one => rfl
  | imag => rfl
  | neg a ih => exact congrArg G.neg (ih x)
  | add a b ha hb => exact congrArgTwo G.add (ha x) (hb x)
  | mul a b ha hb => exact (ha _).trans (congrArg (ScalarWord.act G J a) (hb x))

theorem embed_respects {a b : ScalarWord} (h : ScalarWord.Equivalent G J a b) :
    Equivalent G J H (embed a) (embed b) :=
  fun x => (embed_action G J H a x).trans ((h x).trans (embed_action G J H b x).symm)

theorem embed_reflects {a b : ScalarWord} (h : Equivalent G J H (embed a) (embed b)) :
    ScalarWord.Equivalent G J a b :=
  fun x => (embed_action G J H a x).symm.trans ((h x).trans (embed_action G J H b x))
'''
header = '''import NativeJointOperatorScalarsCore
set_option genInjectivity false

/-! A generated operator ring enlarged by a commuting halving operation.
The point group and the halving laws remain explicit premises here. The
separate meaning module instantiates halving with the literal carried
incidence construction, without changing the native proof checker. -/
namespace Concise.NativeJointIncidenceOperatorCore
open NativeJointOperatorScalarsCore
universe u

structure Halving {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) where
  act : Point → Point
  additive : G.Additive act
  commutes_turn : ∀ x, J.act (act x) = act (J.act x)
  doubles : ∀ x, G.add (act x) (act x) = x

'''
(D / 'NativeJointIncidenceOperatorCore.lean').write_text(header + body + '\nend Word\nend Concise.NativeJointIncidenceOperatorCore\n')
q = (S / 'NativeJointOperatorScalarsQuotient.lean').read_text()
q = q.replace('import NativeJointOperatorScalarsCore', 'import NativeJointIncidenceOperatorCore\nimport NativeJointOperatorScalarsQuotient')
q = q[q.index('import '):]
start = q.index('/-!'); end = q.index('namespace Concise.')
q = q[:start] + '''/-! Equality of generated point actions gives the extended scalar carrier.
The previous ring embeds faithfully; the new halving generator inverts two.
This claims neither inverses for every nonzero scalar nor native membership. -/
''' + q[end:]
q = q.replace('namespace Concise.NativeJointOperatorScalarsQuotient', 'namespace Concise.NativeJointIncidenceOperatorQuotient')
q = q.replace('end Concise.NativeJointOperatorScalarsQuotient', 'end Concise.NativeJointIncidenceOperatorQuotient')
q = q.replace('open NativeJointOperatorScalarsCore', 'open NativeJointOperatorScalarsCore NativeJointIncidenceOperatorCore')
q = q.replace('ScalarWord', 'Word').replace('G J', 'G J H')
q = q.replace('(J : QuarterTurn G)', '(J : QuarterTurn G) (H : Halving G J)')
q = q.replace('def imag : Scalar G J H := ofWord G J H .imag', 'def imag : Scalar G J H := ofWord G J H .imag\ndef half : Scalar G J H := ofWord G J H .half')
q = q[:q.index('\nend Concise.')] + '''

theorem two_mul_half : mul G J H (add G J H (one G J H) (one G J H)) (half G J H) = one G J H :=
  Quotient.sound (Word.two_mul_half G J H)

theorem half_mul_two : mul G J H (half G J H) (add G J H (one G J H) (one G J H)) = one G J H :=
  Quotient.sound (Word.half_mul_two G J H)

def embed : NativeJointOperatorScalarsQuotient.Scalar G J → Scalar G J H :=
  Quotient.lift (fun a => ofWord G J H (Word.embed a))
    (fun _ _ h => Quotient.sound (Word.embed_respects G J H h))

theorem embed_action (a : NativeJointOperatorScalarsQuotient.Scalar G J) (x : Point) :
    act G J H (embed G J H a) x = NativeJointOperatorScalarsQuotient.act G J a x := by
  exact Quotient.inductionOn a (fun a => Word.embed_action G J H a x)

theorem embed_injective (a b : NativeJointOperatorScalarsQuotient.Scalar G J)
    (h : embed G J H a = embed G J H b) : a = b := by
  apply NativeJointOperatorScalarsQuotient.action_faithful G J
  intro x
  exact (embed_action G J H a x).symm.trans
    ((congrArg (fun q => act G J H q x) h).trans (embed_action G J H b x))

theorem embed_zero : embed G J H (NativeJointOperatorScalarsQuotient.zero G J) = zero G J H := rfl
theorem embed_one : embed G J H (NativeJointOperatorScalarsQuotient.one G J) = one G J H := rfl
theorem embed_imag : embed G J H (NativeJointOperatorScalarsQuotient.imag G J) = imag G J H := rfl
theorem embed_neg (a : NativeJointOperatorScalarsQuotient.Scalar G J) :
    embed G J H (NativeJointOperatorScalarsQuotient.neg G J a) = neg G J H (embed G J H a) := by
  exact Quotient.inductionOn a (fun _ => rfl)
theorem embed_add (a b : NativeJointOperatorScalarsQuotient.Scalar G J) :
    embed G J H (NativeJointOperatorScalarsQuotient.add G J a b) = add G J H (embed G J H a) (embed G J H b) := by
  exact Quotient.inductionOn₂ a b (fun _ _ => rfl)
theorem embed_mul (a b : NativeJointOperatorScalarsQuotient.Scalar G J) :
    embed G J H (NativeJointOperatorScalarsQuotient.mul G J a b) = mul G J H (embed G J H a) (embed G J H b) := by
  exact Quotient.inductionOn₂ a b (fun _ _ => rfl)

end Concise.NativeJointIncidenceOperatorQuotient
'''
(D / 'NativeJointIncidenceOperatorQuotient.lean').write_text(q)
