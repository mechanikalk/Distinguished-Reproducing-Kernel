import AbcFaceOutside

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b n p r : X}

/-- Removing a prime from a squarefree product preserves the cap.
    The removed prime cannot occur again in the remaining factor. -/
theorem abc_single_strip (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (pa : am_mul Q e o p a b) (one : AbcCap Q e o b e) :
    AbcCap Q e o a e ∧ ¬ CountDvd Q e o p a := by
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro q j hq tj
    obtain ⟨k,hk,hit,_⟩ := hit_weight w q p hp
    obtain ⟨l,jk⟩ := plus j k
    have jl : Within Q e o j l := ⟨k,hk,jk⟩
    exact within_trans w jl (one q l hq (tally_push w hp hit tj pa jk))
  intro div
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) ha na
  have nj := (multiplicity_support w hp tj).mp div
  obtain ⟨l,je⟩ := plus j e
  have el : Smaller Q e o e l :=
    ⟨j,tally_output w (hit_weight w p) tj,nj,an_swap w je⟩
  have hit : PrimeHit Q e o p p e := .inl ⟨am_refl,am_refl⟩
  exact read_no_back w el (one p l hp (tally_push w hp hit tj pa je))

/-- Each prime reading of the radical is either zero or one. -/
theorem abc_radical_single (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (rad : AbcRadical Q e o n r) :
    AbcCap Q e o r e := by
  have indicator := (abc_radical_iff w hn nn).mp rad
  intro p j hp tj
  rcases cd_decide w hp.1 hn with pn|miss
  · have je := tally_unique w (hit_weight w p) tj ((indicator.2.2 p hp).1 pn)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr je⟩
  have jo := tally_unique w (hit_weight w p) tj ((indicator.2.2 p hp).2 miss)
  exact ⟨e,count_one w,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩

#print axioms abc_single_strip
#print axioms abc_radical_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
