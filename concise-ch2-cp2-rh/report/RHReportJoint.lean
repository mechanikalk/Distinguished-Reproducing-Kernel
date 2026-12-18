import RHReportClosure
import RHReportBand
import RHReportLine

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- The finite packet roots already constructed in the two tables
    satisfy the cleared Gram equalities for every Gaussian norm.
    This uses neither a zeta function nor a zero correspondence. -/
theorem report_packets (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let N := fun n => ∃ z, Gaussian Q e o i z ∧ ¬ SameRow Q z o ∧ NormAt Q e o z n
    (∃ p b s, PacketRoot Q e o (Gaussian Q e o i) K L p b s) ∧
    ∀ q b s, PacketRoot Q e o (Gaussian Q e o i) K L q b s →
      (¬ am_star Q e o s s) ∧ Critical Q e o s ∧
      (∃ t u d k m, am_star Q e o s t ∧ IntrinsicSum Q s t u ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧ IntrinsicSum Q k m o ∧
      ∀ x, N x → ∃ g a, am_mul Q e o x g e ∧ rpow_at Q e o g d a ∧ WeightValue Q e o x m a) := by
  intro N
  have names : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨p,_,b,_,_,s,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := first_packet w pin hi names k' l'
  refine ⟨⟨p,b,s,h⟩,?_⟩
  intro q v z hz
  obtain ⟨_,nonreal,line⟩ := packet_line w pin hi names k' l' hz
  obtain ⟨_,_,_,_,_,_,all⟩ := report_gaussian w hi
  exact ⟨nonreal,line,((all z).2).mp line⟩

/-- All three manuscript comparisons on the same selected pair.
    Internal counts, turns and the nonunit norm are obtained here. -/
theorem report_joint (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, T x y ∧ ¬ T x x) ∧
    (∀ x y, T x y → T y x) ∧
    (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∧
    (∀ k x, (∃ t, Contact.A T k t ∧ T x t) ∨
      ∃ o, (∀ t, ¬ T o t) ∧ Contact.Agree T k x o) ∧
    (∀ k y t s, T k t → T y s → (¬ ∃ i, T k i ∧ T y i) →
      ∃ a, ContactPath T a k y a ∧ KeepsShared T a k) ∧
    (∀ a b x u w z, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a x u → ContactPath T e b u e →
      ContactPath T e b x w → ContactPath T e a w z → T z e) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) :
    let K := PathCompact Q e
    let L := PathPartner Q e
    hs_member K L (∃ o, Origin Q o ∧
    ((∃ i, Turn Q e o i) ∧
    ∀ i s t u, Turn Q e o i → am_star Q e o s t → IntrinsicSum Q s t u → ZRational Q e o u →
    let N := fun n => ∃ z, Gaussian Q e o i z ∧ ¬ SameRow Q z o ∧ NormAt Q e o z n
    ∃ d k m r, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧
      IntrinsicSum Q k m o ∧ IntrinsicSum Q m d r ∧ Whole Q e o m ∧ Whole Q e o r ∧
      ((∀ n, N n → WeightValue Q e o n r e) ↔ IntrinsicSum Q s t e) ∧
      ((∀ n, N n → ∃ g a, am_mul Q e o n g e ∧ rpow_at Q e o g d a ∧
        WeightValue Q e o n m a) ↔ IntrinsicSum Q s t e)) ∧
    (∀ i, Turn Q e o i → let N := fun n => ∃ z, Gaussian Q e o i z ∧ ¬ SameRow Q z o ∧ NormAt Q e o z n
    (∃ p b s, PacketRoot Q e o (Gaussian Q e o i) K L p b s) ∧
    ∀ q b s, PacketRoot Q e o (Gaussian Q e o i) K L q b s →
      (¬ am_star Q e o s s) ∧ Critical Q e o s ∧
      (∃ t u d k m, am_star Q e o s t ∧ IntrinsicSum Q s t u ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧ IntrinsicSum Q k m o ∧
      ∀ x, N x → ∃ g a, am_mul Q e o x g e ∧ rpow_at Q e o g d a ∧ WeightValue Q e o x m a)) ∧
    (∀ i, Turn Q e o i → let N := fun n => ∃ z, Gaussian Q e o i z ∧ ¬ SameRow Q z o ∧ NormAt Q e o z n
    ∃ p n, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ Atom Q e o i p ∧ NormAt Q e o p n ∧
    ∀ s, (Critical Q e o s ↔ ∃ t u d k m, am_star Q e o s t ∧ IntrinsicSum Q s t u ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧ IntrinsicSum Q k m o ∧
      ∃ g a, am_mul Q e o n g e ∧ rpow_at Q e o g d a ∧ WeightValue Q e o n m a) ∧
    (Critical Q e o s ↔ ∃ t u d k m, am_star Q e o s t ∧ IntrinsicSum Q s t u ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧ IntrinsicSum Q k m o ∧
      ∀ x, N x → ∃ g a, am_mul Q e o x g e ∧ rpow_at Q e o g d a ∧ WeightValue Q e o x m a)) ∧
    (∀ l (S : X × X → Prop), (∀ p, S p → report_fiber Q e o l p) → (∃ p, S p) →
      ((∀ R, report_permutation (report_fiber Q e o l) R →
        ∀ p q, S p → report_fiber Q e o l q → R p q → S q) ↔
        (∀ p, S p ↔ report_fiber Q e o l p))) ∧
    ∀ S : X × X → Prop, (∀ p, S p → rc_count Q e o p.1 ∧ rc_count Q e o p.2) →
    (∀ p, S p → report_completion Q e o S p) ∧
    (∀ l, report_levels Q e o (report_completion Q e o S) l ↔ report_levels Q e o S l) ∧
    report_band_closed Q e o (report_completion Q e o S) ∧
    ∀ T, report_band_closed Q e o T → (∀ p, S p → T p) →
      ∀ p, report_completion Q e o S p → T p) := by
  intro K L
  have sol := (report_select h).1
  obtain ⟨_,_,_,pin⟩ := report_marked.mpr h
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact (hs_member_rule sol _).mp ⟨o,ra_origin w,report_residual_line w,
    fun _ hi => report_packets w pin hi k' l',fun _ hi => report_gaussian w hi,
    fun _ _ sub hit => report_fiberwise_permutations w pin sub hit,
    fun _ counts => report_band_completion w counts⟩

#print axioms report_packets
#print axioms report_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
