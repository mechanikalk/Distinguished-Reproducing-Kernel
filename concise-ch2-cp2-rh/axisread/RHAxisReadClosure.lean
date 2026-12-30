import RHAxisReadContacts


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

/-- Exact return at every cell. No inhabitedness assumption
    is needed to state the recovery at all available units. -/
theorem axisread_closure (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t) ∧
    ∀ e, Q e e →
    let K := PathCompact Q e
    let L := PathPartner Q e
    rax_solution Q e K L ∧
    (∀ U V, rax_solution Q e U V ↔
      (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
    (∃ o f, Origin Q o ∧ hs_member K L (GramBounds Q e o f)) ∧
    hs_member K L (
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) ∧
    ((∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    (∀ F : X → X → X → Prop, F = K ∨ F = L →
    let T := ContactLevel (Links F)
    Equivalent Q T ∧
    (∀ i, (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i) ∧
    (∀ x y z, K x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathCompact T i x y z) ∧
    (∀ x y z, L x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathPartner T i x y z) ∧
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (T z z → (Contact.A T z x → Origin T x ∨ ∃ H G i, Contact.Paired T H G ∧ H z i ∧ T i x) ∧
      ∃ u v, Contact.A T z u ∧ Contact.Match T u z z v ∧
        ∀ H G, Contact.Paired T H G → ∀ i j, H z i → G x j → Contact.Match T i j v u))) ∧
    (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      (∀ i, Q i i ↔ ∃ U V, rax_solution R i U V) ∧
      ∀ i, Q i i → let T := PathLevel R i
    Equivalent Q T ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact R i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner R i x y b) ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact T i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner T i x y b)) ∧
    (∀ Z, Z ↔ hs_member K L Z)) := by
  refine ⟨axisread_contacts.mp h,?_⟩
  intro e ee K L
  have prev := axisread_previous.mp ⟨⟨e,e,ee⟩,h⟩
  obtain ⟨o,f,zero,s,info⟩ := (spectral_closure prev).2 e ee
  refine ⟨s,?_,⟨o,f,zero,(hs_member_rule s _).mp (hs_member_read info).1⟩,axisread_record s ee⟩
  intro U V
  exact (hs_literal_solution (Q:=Q) (e:=e) (K:=U) (L:=V)).trans
    ⟨fun h' => ((incidence_equation s).2.1 U V).mp h'.2,fun a =>
      ⟨(hs_literal_solution.mp s).1,((incidence_equation s).2.1 U V).mpr a⟩⟩

/-- An actual nonempty example checked independently of the
    general implication. -/
theorem axisread_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
    (∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t) ∧
    ∀ e, Q e e →
    let K := PathCompact Q e
    let L := PathPartner Q e
    rax_solution Q e K L ∧
    (∀ U V, rax_solution Q e U V ↔
      (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
    (∃ o f, Origin Q o ∧ hs_member K L (GramBounds Q e o f)) ∧
    hs_member K L (
    ((∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) ∧
    ((∃ e, Q e e) ∧
    (∀ e, Q e e → ∃ o f, Origin Q o ∧ Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    (∀ x y, LocalStep Q e f x y ↔ ProjectionLink Q e o e x y) ∧
    (∀ x y, ProjectionLink Q e o e x y ↔ IntrinsicSum Q e x y) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x) ∧
    (∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y)) ∧
    (∀ x y u, ∃ v, PairLink Q x y u v ∧
      ∀ w, PairLink Q x y u w ↔ Contact.Row Q w v) ∧
    (∀ t x k, PairLink Q t x t k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    (∀ F : X → X → X → Prop, F = K ∨ F = L →
    let T := ContactLevel (Links F)
    Equivalent Q T ∧
    (∀ i, (∃ r, ∀ y, F r y i) ↔ Contact.Row Q e i) ∧
    (∀ x y z, K x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathCompact T i x y z) ∧
    (∀ x y z, L x y z ↔ ∃ i r, (∀ t, F r t i) ∧ PathPartner T i x y z) ∧
    (∀ x k t, T k t ↔ ∃ o d z, Origin T o ∧
      PairLink T x k d o ∧ PairLink T d o x z ∧ T t z ∧
      (T z z → (Contact.A T z x → Origin T x ∨ ∃ H G i, Contact.Paired T H G ∧ H z i ∧ T i x) ∧
      ∃ u v, Contact.A T z u ∧ Contact.Match T u z z v ∧
        ∀ H G, Contact.Paired T H G → ∀ i j, H z i → G x j → Contact.Match T i j v u))) ∧
    (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      (∀ i, Q i i ↔ ∃ U V, rax_solution R i U V) ∧
      ∀ i, Q i i → let T := PathLevel R i
    Equivalent Q T ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact R i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner R i x y b) ∧
    (∀ x y a, PathCompact Q i x y a ↔ PathCompact T i x y a) ∧
    (∀ x y b, PathPartner Q i x y b ↔ PathPartner T i x y b)) ∧
    (∀ Z, Z ↔ hs_member K L Z)) := by
  obtain ⟨X,Q,h,_⟩ := pointlaw_exists
  have a := axisread_previous.mpr h
  exact ⟨X,Q,a,axisread_closure a.2⟩

#print axioms axisread_closure
#print axioms axisread_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
