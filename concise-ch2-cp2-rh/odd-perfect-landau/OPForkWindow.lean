import OPForkContact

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


/-- At two or more marks, a unit is equivalent to failure of
    contact on a much smaller class of test counts. Only norms
    at even inputs below L^H with no new prime are tested.
    In the other case at least 2^(H−1)−1 rows pass at once. -/
theorem op_fork_window (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    ∀ b T A C j L z V v m g H Y U J k i l (E R : X → Prop),
    rc_count Q e o b → Smaller Q e o d T → rc_count Q e o L →
    IntrinsicSum Q m e g → OPRowProduct Q e o R H Y →
    (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
      ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) →
    (∀ p r q i, R p → R r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
      (¬ SameRow Q p r) → CountCoprime Q e o q i) →
    rpow_at Q e o L H U → IntrinsicSum Q J e H → rpow_at Q e o d H k →
    rpow_at Q e o d J i → IntrinsicSum Q l e i → (¬ SameRow Q l o) →
    ((∃ p, R p ∧ OPNestRead Q e o d b p e) ↔
      ∀ x a n, rc_count Q e o x → CountDvd Q e o d x → Smaller Q e o x U →
        am_mul Q e o x x a → IntrinsicSum Q a e n → OPForkHistory Q e o d x n →
        ¬ OPDistanceContact Q e o d b T R n) ∧
    ((∃ p, R p ∧ OPNestRead Q e o d b p e) ∨
      ∃ M' S P', OPContactMinimum Q e o d b R M' ∧ Within Q e o M' U ∧
        OPRowProduct Q e o S l P' ∧ ∀ x, S x → rc_count Q e o x ∧
          CountDvd Q e o d x ∧ Smaller Q e o x M' ∧
          ∃ a n, am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountDvd Q e o M' n ∧
            OPForkHistory Q e o d x n ∧ OPDistanceContact Q e o d b T R n) := by
  intro b T A C j L z V v m g H Y U J k i l E R hb dt hl me prod pick apart hi je pow prev le nl
  have lift : ∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q := by
    intro p rp
    obtain ⟨q,entry,_⟩ := pick p rp
    exact ⟨q,entry⟩
  have test : ∀ y, OPDistanceContact Q e o d b T R y ↔ OPDivisorContact Q e o d b R y :=
    fun _ => op_contact_distances w two hb dt lift
  have read : ∀ p, R p → ∃ q, OPNestRead Q e o d b p q := by
    intro p rp
    obtain ⟨q,entry⟩ := lift p rp
    exact ⟨q,entry.1⟩
  rcases op_fork_contact w two prod read apart je pow prev le with
    unit|⟨M',B,u,t',first,rows,all,_,_,_,S,P',_,_,rest,drop,each⟩
  · exact ⟨⟨fun _ _ _ n _ _ _ _ _ _ hit => op_contact_unit w unit ((test n).mp hit),
      fun _ => unit⟩,.inl unit⟩
  have bound := op_delete_bound w hl rows
    (fun c bc => (op_contact_band w two me pick (all c bc)).2.1) hi
  refine ⟨⟨fun unit => (op_contact_unit w unit first.2.2.1).elim,?_⟩,
    .inr ⟨M',S,P',first,bound,rest,?_⟩⟩
  · intro no
    obtain ⟨x,sx⟩ := op_crowd_row rest nl
    obtain ⟨hx,dx⟩ := ((drop x).mp sx).1
    obtain ⟨_,a,n,xx,ae,_,pass,old⟩ := each x sx
    have xu := (op_bound w (op_period_power_count w hl hi) hx.1).resolve_left fun ux =>
      read_no_back w hx.2.1 (within_trans w bound ux)
    exact (no x a n hx.1 dx xu xx ae old ((test n).mpr pass)).elim
  intro x sx
  obtain ⟨hx,dx⟩ := ((drop x).mp sx).1
  obtain ⟨_,a,n,xx,ae,mn,pass,old⟩ := each x sx
  exact ⟨hx.1,dx,hx.2.1,a,n,xx,ae,mn,old,(test n).mpr pass⟩

#print axioms op_fork_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
