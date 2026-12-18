import RHBareReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- One actual answer decides which reading to return, even on a
    prospective input with no assumed frame or decidable equality. -/
theorem bare_decide (hit : ContactArea (ContactLevel Q) x y p z) :
    (∃ i, Q i i) ∨ ¬ ∃ i, Q i i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,a⟩,_⟩ := hit
  exact a.imp And.left And.left

/-- Exact return is pointwise equality. A diagonal contact
    selects the second reading. Its absence selects the first. -/
theorem bare_fixed (h : Concise.ContactInput.datum Q) :
    let A (T : X → X → Prop) (x y : X) :=
      ∀ p q z, ContactArea (ContactLevel T) x y p z ↔ ContactArea (ContactLevel T) x y q z
    let B (T : X → X → Prop) (x y : X) :=
      ∃ b n, Origin (A T) b ∧ IntrinsicSum (A T) y n b ∧ A T x n
    let ret (T : X → X → Prop) (x y : X) :=
      ((∃ i, T i i) ∧ B T x y) ∨ ((¬ ∃ i, T i i) ∧ A T x y)
    Equivalent Q (ret Q) := by
  intro A B ret
  obtain ⟨e,⟨o,f,M,D,P,w⟩,_⟩ := rw_comparison.mp (op_prior.mpr h)
  obtain ⟨cases,off,live⟩ := bare_readback w
  rcases cases with ⟨a,_⟩|⟨b,_⟩
  · have no : ¬ ∃ i, Q i i := by
      rintro ⟨i,ii⟩
      exact off ((a e e).mp ((ap_contact ((un_level w).mpr (.inl ii))).mp ii))
    exact fun x y => (a x y).trans
      ⟨fun t => .inr ⟨no,t⟩,fun t => (t.resolve_left (fun s => no s.1)).2⟩
  have yes : ∃ i, Q i i := ⟨e,(b e e).mpr live⟩
  exact fun x y => (b x y).trans
    ⟨fun t => .inl ⟨yes,t⟩,fun t => (t.resolve_right (fun s => s.1 yes)).2⟩

/-- Equality of the pattern of constant cells already transports
    the entire second reading, including its blank and addition. -/
theorem bare_both (same : Equivalent Q R) :
    Equivalent
      (fun x y => ∃ b n, Origin Q b ∧ IntrinsicSum Q y n b ∧ Q x n)
      (fun x y => ∃ b n, Origin R b ∧ IntrinsicSum R y n b ∧ R x n) :=
  fun x y => exists_congr (fun b => exists_congr (fun n =>
    and_congr (same.origin b) (and_congr (same.sum y n b) (same x n))))

/-- No geometric condition on the rival R is supplied. Its
    equality test selects precisely the two recovered relations. -/
theorem bare_shared (h : Concise.ContactInput.datum Q) (same : ∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) :
    let A (T : X → X → Prop) (x y : X) :=
      ∀ p q z, ContactArea (ContactLevel T) x y p z ↔ ContactArea (ContactLevel T) x y q z
    let B (T : X → X → Prop) (x y : X) :=
      ∃ b n, Origin (A T) b ∧ IntrinsicSum (A T) y n b ∧ A T x n
    let ret (T : X → X → Prop) (x y : X) :=
      ((∃ i, T i i) ∧ B T x y) ∨ ((¬ ∃ i, T i i) ∧ A T x y)
    Equivalent (A Q) (A R) ∧ Equivalent (B Q) (B R) ∧
    (Equivalent R (ret R) ↔ Equivalent R (A Q) ∨ Equivalent R (B Q)) := by
  intro A B ret
  have a : Equivalent (A Q) (A R) := by
    intro x y
    exact ⟨fun f p q z => (same x y p z).symm.trans
      ((f p q z).trans (same x y q z)),fun f p q z => (same x y p z).trans
      ((f p q z).trans (same x y q z).symm)⟩
  have b : Equivalent (B Q) (B R) := bare_both a
  refine ⟨a,b,?_,fun alt => bare_fixed ((bare_return h).2.2 R alt).1⟩
  intro fixed
  obtain ⟨e,_,_,_,_,total,_⟩ := bare_datum h
  obtain ⟨z,one⟩ := total e e e
  have hit := (same e e e z).mp ((one z).mpr am_refl)
  rcases bare_decide hit with yes|no
  · right
    intro x y
    apply (fixed x y).trans
    apply Iff.trans _ (b x y).symm
    exact ⟨fun t => (t.resolve_right (fun s => s.1 yes)).2,fun t => .inl ⟨yes,t⟩⟩
  left
  intro x y
  apply (fixed x y).trans
  apply Iff.trans _ (a x y).symm
  exact ⟨fun t => (t.resolve_left (fun s => no s.1)).2,fun t => .inr ⟨no,t⟩⟩

#print axioms bare_decide
#print axioms bare_fixed
#print axioms bare_both
#print axioms bare_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
