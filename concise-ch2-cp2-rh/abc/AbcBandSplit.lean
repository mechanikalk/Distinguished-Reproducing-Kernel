import AbcBandLower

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

variable {B H : X}

/-- A single crossing of m gives the two failures of return.
    The converse uses the full consecutive gcd split. -/
theorem abc_band_split (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hm : rc_count Q e o m)
    (pre : AbcFoldPrefix Q e o m B) (clock : AbcWindow Q e o H t)
    (nH : Within Q e o n H) (bx : rpow_at Q e o B t x) :
    ((¬ CountDvd Q e o n x) ∧ (¬ CongruentCount Q e o n x e)) ↔
      ∃ p q, CountPrime Q e o p ∧ CountPrime Q e o q ∧
        CountDvd Q e o p n ∧ CountDvd Q e o q n ∧ Within Q e o q m ∧ Smaller Q e o m p := by
  refine ⟨fun pair => abc_band_mixed w hn nn hm pre clock nH bx pair.1 pair.2,?_⟩
  rintro ⟨p,q,hp,hq,pn,qn,qm,mp⟩
  constructor
  · intro nx
    have pB := abc_prime_of_power w hp pre.1 bx (cd_trans w pn nx)
    exact read_no_back w mp ((pre.2.2 p hp).mp pB)
  intro one
  exact hq.2.2.1 (((abc_window_one w clock hn nn nH pre.1 pre.2.1 bx).mp one)
    q hq.1 qn ((pre.2.2 q hq).mpr qm))

/-- Every positive height above the unit has a coprime decomposition. -/
theorem abc_band_unit (w : rw_marked Q e o f M D P)
    (ec : Smaller Q e o e c) : ∃ b n r, AbcPoint Q e o e b c n r := by
  obtain ⟨b,hb,nb,eb⟩ := ec
  have hc := count_add w (count_one w) hb eb
  have nc := abc_add_live w (count_one w) hb (am_one_live w) eb
  obtain ⟨n,hn,bc⟩ := cd_mul w hb hc
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w bc nb nc)
  refine ⟨b,n,r,count_one w,hb,am_one_live w,nb,?_,eb,⟨b,am_one_left,bc⟩,rad⟩
  rintro p hp ⟨q,hq,pq⟩ _
  exact (factor_one w hp hq pq).1

#print axioms abc_band_split
#print axioms abc_band_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
