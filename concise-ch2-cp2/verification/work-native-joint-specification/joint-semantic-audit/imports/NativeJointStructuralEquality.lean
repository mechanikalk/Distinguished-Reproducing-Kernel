import NativeJointDecidable

/-! Structural Boolean comparison of the erased raw syntax. Its computation
contains no typed equality-proof construction. Correctness is proved separately. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralEquality
open NativeJointSyntax NativeJointElaboration

def termEq : Term → Term → Bool
  | .bound n, .bound m | .free n, .free m => n == m
  | .zero, .zero | .one, .one => true
  | .boolean a, .boolean b => a == b
  | .neg a, .neg b | .inv a, .inv b | .star a, .star b
  | .fst a, .fst b | .snd a, .snd b => termEq a b
  | .add a b, .add c d | .mul a b, .mul c d | .pair a b, .pair c d
  | .app a b, .app c d | .cons a b, .cons c d | .map a b, .map c d
  | .sum a b, .sum c d => termEq a c && termEq b d
  | .lam a t, .lam b u => (a == b) && termEq t u
  | .nil a, .nil b => a == b
  | .ite a b c, .ite d e f => termEq a d && termEq b e && termEq c f
  | _, _ => false

def formulaEq : Formula → Formula → Bool
  | .truth, .truth | .falsity, .falsity => true
  | .eq a b, .eq c d => termEq a c && termEq b d
  | .conj a b, .conj c d | .imp a b, .imp c d => formulaEq a c && formulaEq b d
  | .all a p, .all b q | .ex a p, .ex b q => (a == b) && formulaEq p q
  | _, _ => false

def typedFormulaEq (p q : TypedFormula Γ) : Bool :=
  formulaEq (eraseFormula p) (eraseFormula q)

end Concise.NativeJointStructuralEquality
