import EscapeNum
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

open NativeIncidencePlane (Numeral)
variable {P : Pt Extension → Pt Extension → Prop}

theorem real_spine (eq : Equivalent Q P) : Spine P pe pf po :=
  (move_tests (model_tests Extension) eq).1.geometry.spine

theorem real_plus (eq : Equivalent Q P) (x y : Ground) :
    Plus P pe pf (realPt x) (realPt y) (realPt (x+y)) := by
  apply (gap_plus (model_tests Extension) eq _ _ _).mp
  apply (model_plus_iff (Cplx.ofReal x) (Cplx.ofReal y) _).mpr
  exact pair_eq (Cplx.ext rfl (add0 𝟘).symm) rfl

theorem real_times (eq : Equivalent Q P) (x y : Ground) :
    Times P pe pf (realPt x) (realPt y) (realPt (x*y)) := by
  apply (gap_times (model_tests Extension) eq _ _ _).mp
  apply (model_times_iff (Cplx.ofReal x) (Cplx.ofReal y) _).mpr
  apply pair_eq _ rfl
  apply Cplx.ext
  · change x*y = x*y + -((𝟘:Ground)*𝟘)
    rw [mul_zero,neg_zero,add0]
  change 𝟘 = x*𝟘+𝟘*y
  rw [mul_zero,zero_mul,add0]

theorem real_adjoint (eq : Equivalent Q P) (x : Ground) :
    Adjoint P pe pf (realPt x) (realPt x) :=
  (gap_adjoint (model_tests Extension) eq _ _).mp
    ((model_adjoint_iff (Cplx.ofReal x) _).mpr (pair_eq (Cplx.ext rfl neg_zero.symm) rfl))

theorem real_numeral (eq : Equivalent Q P) (n : Nat) :
    Numeral P pe pf n (realPt (num n)) := by
  induction n with
  | zero => exact (real_spine eq).origin
  | succ n ih => exact ⟨_,ih,real_plus eq (num n) 𝟙⟩

theorem mark_num (eq : Equivalent Q P) (n : Nat) : Mark P pe (realPt (num n)) := by
  induction n with
  | zero => exact .zero (real_spine eq).origin
  | succ n ih =>
    have p := real_spine eq
    exact ih.step ((p.incidence.projective_plus p.moves _ _ _).mpr (real_plus eq (num n) 𝟙))

theorem num_succ_ne (n : Nat) : num (n+1) ≠ 𝟘 := by
  have eq : Equivalent (Q (F:=Extension)) Q := fun _ _ => Iff.rfl
  have h := (model_tests Extension).1.geometry
  have p := h.spine
  intro z
  have bad : Origin Q (realPt (num (n+1))) := by rw [z]; exact p.origin
  exact Polar.no_return p h.anchor (mark_num eq n)
    ((p.incidence.projective_plus p.moves _ _ _).mpr (real_plus eq (num n) 𝟙)) bad

/- The complex unit already gives a generator before any assertion
   about coverage or the existence of intersections. -/
theorem real_basic (eq : Equivalent Q P) :
    ∃ i, Generator P pe i ∧ Basis.Basic P pe pf i := by
  have d := model_tests Extension
  have dp := move_tests d eq
  have h := dp.1.geometry
  have p := h.spine
  have m := twin_mobile dp (gap_twin d eq (model_twin Extension))
  obtain ⟨a,sq,star,_⟩ := imaginary
  have prod : a*a†=𝟙 := by rw [star,mul_neg,sq,neg_neg]
  have sum : a+a†=𝟘 := by rw [star,addN]
  have gen : Generator P pe (a,𝟘) := phase_generator p h.anchor
    ⟨(a†,𝟘),(gap_adjoint d eq _ _).mp (model_adjoint a),
      (gap_times d eq _ _ _).mp ((model_times_iff a a† _).mpr (pair_eq prod.symm rfl)),
      (gap_plus d eq _ _ _).mp ((model_plus_iff a a† _).mpr (pair_eq sum.symm rfl))⟩
  have turn := (generator_iff m).mp gen
  exact ⟨_,gen,turn.panel,Polar.no_return p h.anchor,turn.turn⟩

#print axioms real_spine
#print axioms real_plus
#print axioms real_times
#print axioms real_adjoint
#print axioms real_numeral
#print axioms mark_num
#print axioms num_succ_ne
#print axioms real_basic
end Escape
end Concise.FieldModel

