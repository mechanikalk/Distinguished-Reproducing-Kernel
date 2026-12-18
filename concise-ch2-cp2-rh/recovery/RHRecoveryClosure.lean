import RHRecoverySelection
import RHRecoveryDatum
import RHRecoveryBoundary
import RHFrameClosure
import RHGaugeClosure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop}

/-- Recover the literal frame with the canonical displacement. The
    blank is unique and every permitted displacement at the recovered
    mark agrees on output rows. The mark itself need not be unique. -/
theorem recovery_frame :
    let T := ContactLevel Q
    let S (x y : X) := ∃ b n, Origin T b ∧ IntrinsicSum T y n b ∧ T x n
    ((Equivalent Q T ∨ Equivalent Q S) ∧ ∃ e, DistinctAxis T e ∧
    (∀ x y, ∃ p q u v, RawRead T e p q u ∧ RawRead T e q p v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ a, (Contact.A T e a ∧ Contact.Match T x y e a) ↔ RawRead T e v u a) ∧
    ∃ f, T f f ∧
    (∀ k x y, Contact.Agree T k x y ↔
      ∃ u, LocalStep T e f x u ∧ ∀ v, LocalStep T e f y v → Contact.Agree T k u v) ∧
    (∀ k x, (Contact.A T k x ∧ Contact.Agree T k x k) ↔
      ∃ u, TestAt T f e x u ∧ TestAt T f e k u)) ↔
    ∃ i o, sgl_frame Q i o (FrameShift Q i) ∧
      (∀ D, pmv_pair Q D D → sgl_row Q i D) ∧
      (∀ x, Origin Q x ↔ x = o) ∧
      (∀ j a N, sgl_frame Q j a N → a = o) ∧
      ∀ a N, sgl_frame Q i a N → ∀ x u y, N x u → FrameShift Q i x y → SameRow Q u y := by
  intro T S
  apply recovery_datum.symm.trans
  constructor
  · intro h
    obtain ⟨i,o,M,fr,row⟩ := sgl_literal.mp h
    exact ⟨i,o,frame_shift fr,row,frame_origin_iff fr,
      fun _ _ _ other => frame_origin_unique fr other,
      fun _ _ other _ _ _ => frame_agree other⟩
  rintro ⟨i,o,fr,row,_⟩
  exact sgl_literal.mpr ⟨i,o,_,fr,row⟩

/-- The local comparisons are inhabited. Record them using the
    normalized solution at the same contact. -/
theorem recovery_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
    Q e e ∧ rax_solution Q e K L ∧ DistinctAxis Q e ∧
    hs_member K L ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) := by
  obtain ⟨X,R,h⟩ := hs_direct_datum
  obtain ⟨_,e,pin,localTests⟩ := recovery_datum.mp h
  obtain ⟨loop,K,L,s⟩ := recovery_tests.mpr localTests
  exact ⟨X,ContactLevel R,e,K,L,loop,s,pin,(hs_member_rule s _).mp localTests⟩

#print axioms recovery_frame
#print axioms recovery_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
