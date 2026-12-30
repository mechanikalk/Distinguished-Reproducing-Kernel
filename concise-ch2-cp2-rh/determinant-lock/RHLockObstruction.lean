import RHLockMap
import RHLockFour

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

variable {K ι : Type} (R : Ops K) (s : Coordinates R ι)
local infix:50 " ≋ " => R.same
local infixl:70 " ⊗ₗ " => R.mul

/-- For an identity Gram matrix the double sum reduces to one
    diagonal contribution per coordinate. -/
theorem pairing_eye (x y : ι → K) :
    pairing R s s.eye x y ≋ s.sum (fun i => R.bar (x i) ⊗ₗ y i) := by
  apply s.respect
  intro i
  exact R.trans (s.respect (fun j => R.comm (R.bar (x i) ⊗ₗ y j) (s.eye i j)))
    (s.pick i (fun j => R.bar (x i) ⊗ₗ y j))

def diagonal (d : ι → K) (i j : ι) := d i ⊗ₗ s.eye i j

theorem act_diagonal (d x : ι → K) (i : ι) :
    act R s (diagonal R s d) x i ≋ d i ⊗ₗ x i :=
  R.trans (s.respect (fun j => R.ma (d i) (s.eye i j) (x j)))
    (R.trans (s.factor (d i) (fun j => s.eye i j ⊗ₗ x j)) (R.mc (R.refl _) (s.pick i x)))

theorem diagonal_preserves (d : ι → K) (p : ∀ i, phase R (d i)) :
    preserves R s s.eye (diagonal R s d) := by
  intro x y
  apply R.trans (pairing_same R s s.eye (act_diagonal R s d x) (act_diagonal R s d y))
  apply R.trans (pairing_eye R s _ _)
  apply R.trans _ (R.symm (pairing_eye R s x y))
  apply s.respect
  intro i
  exact R.trans (R.mc (R.bmul (d i) (x i)) (R.refl _))
    (R.trans (medial R _ _ _ _)
      (R.trans (R.mc (R.trans (R.comm _ _) (p i)) (R.refl _)) (R.mu _)))

/-- Testing against the coordinate vectors detects every entry. -/
theorem eye_nondegenerate (bar_eye : ∀ i j, R.bar (s.eye i j) ≋ s.eye i j) :
    (∀ x, (∀ y, pairing R s s.eye x y ≋ R.zero) → ∀ i, x i ≋ R.zero) ∧
    (∀ y, (∀ x, pairing R s s.eye x y ≋ R.zero) → ∀ i, y i ≋ R.zero) := by
  constructor
  · intro x h i
    have e := R.trans (pairing_eye R s x (s.eye i))
      (R.trans (s.respect (fun j => R.comm (R.bar (x j)) (s.eye i j)))
        (s.pick i (fun j => R.bar (x j))))
    exact R.trans (R.symm (R.invol _))
      (R.trans (R.bc (R.trans (R.symm e) (h (s.eye i)))) R.bzero)
  intro y h i
  have e := R.trans (pairing_eye R s (s.eye i) y)
    (R.trans (s.respect (fun j => R.mc (bar_eye i j) (R.refl (y j)))) (s.pick i y))
  exact R.trans (R.symm e) (h (s.eye i))

theorem four_hermitian (c : Coordinates four ι)
    (bar_sum : ∀ v, four.bar (c.sum v) = c.sum (fun i => four.bar (v i))) (x y : ι → Four) :
    four.bar (pairing four c c.eye x y) = pairing four c c.eye y x := by
  apply four.trans (four.bc (pairing_eye four c x y))
  apply four.trans (bar_sum _)
  apply four.trans _ (four.symm (pairing_eye four c y x))
  apply c.respect
  intro i
  exact four.trans (four.bmul _ _) (four.trans (four.mc (four.invol _) (four.refl _)) (four.comm _ _))

/-- The two Gram matrices used in the obstruction give nondegenerate
    Hermitian forms. Both left and right radicals vanish. -/
theorem four_standard :
    (∀ x y, four.bar (pairing four (space four) (eye3 four) x y) =
      pairing four (space four) (eye3 four) y x) ∧
    (∀ x y, four.bar (pairing four (plane four) (eye2 four) x y) =
      pairing four (plane four) (eye2 four) y x) ∧
    (∀ x, (∀ y, pairing four (space four) (eye3 four) x y = Four.z) → ∀ idx, x idx = Four.z) ∧
    (∀ y, (∀ x, pairing four (space four) (eye3 four) x y = Four.z) → ∀ idx, y idx = Four.z) ∧
    (∀ x, (∀ y, pairing four (plane four) (eye2 four) x y = Four.z) → ∀ idx, x idx = Four.z) ∧
    (∀ y, (∀ x, pairing four (plane four) (eye2 four) x y = Four.z) → ∀ idx, y idx = Four.z) := by
  have add (x y : Four) : four.bar (four.add x y) = four.add (four.bar x) (four.bar y) := by
    cases x <;> cases y <;> rfl
  have three := eye_nondegenerate four (space four) (by
    intro r t; cases r <;> cases t <;> rfl)
  have two := eye_nondegenerate four (plane four) (by
    intro r t; cases r <;> cases t <;> rfl)
  refine ⟨four_hermitian (space four) ?_,four_hermitian (plane four) ?_,three.1,three.2,two⟩
  · intro v
    exact Eq.trans (add (v .i) (four.add (v .j) (v .k)))
      (congrArg (four.add (four.bar (v .i))) (add (v .j) (v .k)))
  exact fun v => add (v .i) (v .j)

/-- For every choice of the two forms over Four, the image consists
    exactly of locked pairs with common determinant one. -/
theorem four_image_iff {H A : TripleIndex → TripleIndex → Four}
    {G B : PairIndex → PairIndex → Four} (h : locked four H G (A,B)) :
    (∃ U V t, source four H G U V t ∧ equal four (phi four U V t).1 A ∧
      equal four (phi four U V t).2 B) ↔ det3 four A = Four.u := by
  constructor
  · rintro ⟨U,V,t,src,ha,_⟩
    have ne : t ≠ Four.z := by
      intro eq
      cases eq
      have impossible : Four.z = Four.u := src.1
      cases impossible
    exact four.trans (four.symm (det3_equal four ha))
      (four.trans (image four H G src).2.1 ((four_root t).mpr ne).2)
  intro ha
  have hb := four.trans (four.symm h.2.2) ha
  exact ⟨A,B,Four.u,⟨rfl,h.1,h.2.1,ha,hb⟩,fun _ _ => rfl,fun _ _ => rfl⟩

/-- The matched pair diag(a,1,1) and diag(a,1) has common determinant a.
    It preserves the standard forms but cannot come from the scalar map. -/
theorem four_obstruction :
    ∃ A B, locked four (eye3 four) (eye2 four) (A,B) ∧ det3 four A = Four.a ∧
      ¬ ∃ U V t, source four (eye3 four) (eye2 four) U V t ∧
        equal four (phi four U V t).1 A ∧ equal four (phi four U V t).2 B := by
  let d := TripleIndex.rec (motive:=fun _ => Four) Four.a Four.u Four.u
  let g := PairIndex.rec (motive:=fun _ => Four) Four.a Four.u
  let A := diagonal four (space four) d
  let B := diagonal four (plane four) g
  have ha := diagonal_preserves four (space four) d (by intro r; cases r <;> rfl)
  have hb := diagonal_preserves four (plane four) g (by intro r; cases r <;> rfl)
  have h : locked four (eye3 four) (eye2 four) (A,B) := ⟨ha,hb,rfl⟩
  refine ⟨A,B,h,rfl,?_⟩
  intro pre
  have impossible : Four.a = Four.u := (four_image_iff h).mp pre
  cases impossible

#print axioms pairing_eye
#print axioms diagonal
#print axioms act_diagonal
#print axioms diagonal_preserves
#print axioms eye_nondegenerate
#print axioms four_hermitian
#print axioms four_standard
#print axioms four_image_iff
#print axioms four_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
