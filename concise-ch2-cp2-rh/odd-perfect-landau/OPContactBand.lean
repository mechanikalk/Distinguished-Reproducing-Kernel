import OPContactMinimum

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


variable {E R : X → Prop}

/-- Transfer a least prime to the chosen reading of its mark
    before using the upper bound and the omitted rows. -/
theorem op_contact_band {T A C L V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (me : IntrinsicSum Q m e g)
    (pick : ∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
        ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c)
    (factor : OPContactFactor Q e o d b R c) :
    Within Q e o g c ∧ Within Q e o c L ∧ ¬ E c := by
  obtain ⟨hc,p,q,rp,rd,cq,_⟩ := factor
  obtain ⟨r,entry,clear⟩ := pick p rp
  have cr := cd_move w cq am_refl (op_nest_same w two am_refl rd entry.1)
  have band := entry.2.2.2.1
  obtain ⟨mc,miss⟩ := clear c hc cr
  exact ⟨op_many_succ w mc me,within_trans w (divisor_within w hc.1 band.2.1 cr) band.2.2,miss⟩

/-- Below the minimum one mark has cofactor coprime to the test
    count. This applies even if the count has many prime divisors. -/
theorem op_contact_miss (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (prod : OPRowProduct Q e o R h v)
    (pick : ∀ p, R p → ∃ q, OPNestRead Q e o d b p q)
    (first : OPContactMinimum Q e o d b R m)
    (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) (ym : Smaller Q e o y m) :
    ∃ p q, R p ∧ OPNestRead Q e o d b p q ∧ CountCoprime Q e o q y :=
  (op_contact_decide w two prod pick hy).resolve_left fun hit =>
    read_no_back w ym (first.2.2.2 y hy ny hit)

/-- A unit cofactor prevents contact at every count. -/
theorem op_contact_unit (w : rw_marked Q e o f M D P)
    (unit : ∃ p, R p ∧ OPNestRead Q e o d b p e) : ¬ OPDivisorContact Q e o d b R y := by
  obtain ⟨p,rp,rd⟩ := unit
  intro hit
  obtain ⟨c,hc,⟨i,hi,ci⟩,_⟩ := hit p e rp rd
  exact hc.2.2.1 (factor_one w hc.1 hi ci).1

#print axioms op_contact_band
#print axioms op_contact_miss
#print axioms op_contact_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
