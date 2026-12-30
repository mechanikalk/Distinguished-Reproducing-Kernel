import OPContactBand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- For the selected groups of size T above two, the distance
    test through L^H detects exactly whether a unit occurs.
    In the other case the first successful count is a product
    of H distinct least prime divisors outside the omitted rows. -/
theorem op_contact_window (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    ∀ b T A C j L z V v m g H Y x u (E R : X → Prop),
    rc_count Q e o b → Smaller Q e o d T → rc_count Q e o L →
    rc_count Q e o m → IntrinsicSum Q m e g → OPRowProduct Q e o R H Y →
    (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
      ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) →
    (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
      (¬ SameRow Q p r) → CountCoprime Q e o q i) →
    rpow_at Q e o g H x → rpow_at Q e o L H u →
    ((∃ p, R p ∧ OPNestRead Q e o d b p e) ↔
      ∀ y, rc_count Q e o y → (¬ SameRow Q y o) → Within Q e o y u →
        ¬ OPDistanceContact Q e o d b T R y) ∧
    ((∃ p, R p ∧ OPNestRead Q e o d b p e) ∨
      ∃ n B, OPContactMinimum Q e o d b R n ∧ OPDistanceContact Q e o d b T R n ∧
        OPRowProduct Q e o B H n ∧
        (∀ c, B c → OPContactFactor Q e o d b R c ∧
          Within Q e o g c ∧ Within Q e o c L ∧ ¬ E c) ∧
        Within Q e o x n ∧ Within Q e o n u ∧ (Smaller Q e o e H → Smaller Q e o x n) ∧
        ∀ y, rc_count Q e o y → (¬ SameRow Q y o) → Smaller Q e o y n →
          ∃ p q, R p ∧ OPNestRead Q e o d b p q ∧ CountCoprime Q e o q y) := by
  intro b T A C j L z V v m g H Y x u E R hb dt hl hm me prod pick apart lo hi
  have read : ∀ p, R p → ∃ q, OPNestRead Q e o d b p q := by
    intro p rp
    obtain ⟨q,entry,_⟩ := pick p rp
    exact ⟨q,entry.1⟩
  have lift : ∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q := by
    intro p rp
    obtain ⟨q,entry,_⟩ := pick p rp
    exact ⟨q,entry⟩
  have test : ∀ y, OPDistanceContact Q e o d b T R y ↔ OPDivisorContact Q e o d b R y :=
    fun _ => op_contact_distances w two hb dt lift
  rcases op_contact_minimum w two prod read apart with unit|⟨n,B,first,rows,all⟩
  · exact ⟨⟨fun _ y _ _ _ hit => op_contact_unit w unit ((test y).mp hit),fun _ => unit⟩,
      .inl unit⟩
  have band := fun c bc => op_contact_band w two me pick (all c bc)
  have hg := rc_succ hm me
  obtain ⟨xn,nu⟩ := op_contact_bounds w hg hl rows
    (fun c bc => ⟨(band c bc).1,(band c bc).2.1⟩) lo hi
  have yes := (test n).mpr first.2.2.1
  refine ⟨⟨fun unit => (op_contact_unit w unit first.2.2.1).elim,
    fun no => (no n first.1 first.2.1 nu yes).elim⟩,.inr ⟨n,B,first,yes,rows,
    fun c bc => ⟨all c bc,band c bc⟩,xn,nu,?_,?_⟩⟩
  · exact fun many => op_contact_strict w hg (roc_live w hm me) rows
      (fun c bc => (band c bc).1) many lo
  exact fun _ => op_contact_miss w two prod read first

#print axioms op_contact_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
