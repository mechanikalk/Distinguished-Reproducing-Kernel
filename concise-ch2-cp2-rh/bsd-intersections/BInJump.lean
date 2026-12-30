import BInPass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f m x y : X}

/-- Read the two consecutive increments of the signed double total
    ending at m. Their difference uses only the three endpoint readings. -/
def BInJump (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (m x : X) : Prop :=
  ∃ a b u v z r s, rc_count Q e o a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q b e m ∧
    BOTotal Q e o F a u ∧ BOTotal Q e o F b v ∧ BOTotal Q e o F m z ∧
    IntrinsicSum Q u r v ∧ IntrinsicSum Q v s z ∧ IntrinsicSum Q r x s

/-- Every reading of the three endpoints recovers the same coefficient
    row, and each name for that row gives such a reading. -/
theorem bin_jump_iff (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (ne : ¬ SameRow Q m e)
    (mx : F m x) : BInJump Q e o F m y ↔ SameRow Q x y := by
  have sums := bo_sum_data w data
  constructor
  · rintro ⟨a,b,u,v,z,l,t,ha,ab,bm,first,mid,last,ul,vt,ly⟩
    have hb := rc_succ ha ab
    obtain ⟨r,br⟩ := bo_exists w data (rc_null am_refl) hb
    obtain ⟨s,ms⟩ := bo_exists w data (rc_null am_refl) hm
    have rl := (an_group w).cancel (bk_next w sums ha ab first br mid) ul am_refl
    have st := (an_group w).cancel (bk_next w sums hb bm mid ms last) vt am_refl
    exact (an_group w).cancel ((ag_rows w rl am_refl st).mp
      (bk_next w data hb bm br mx ms)) ly am_refl
  intro xy
  obtain ⟨b,hb,bm⟩ := (rc_cases hm).resolve_left nm
  have nb : ¬ SameRow Q b o := fun bo => ne (am_rev ((rc_add_zero w bo).mp (an_swap w bm)))
  obtain ⟨a,ha,ab⟩ := (rc_cases hb).resolve_left nb
  obtain ⟨u,first⟩ := bo_exists w sums (rc_null am_refl) ha
  obtain ⟨v,mid⟩ := bo_exists w sums (rc_null am_refl) hb
  obtain ⟨z,last⟩ := bo_exists w sums (rc_null am_refl) hm
  obtain ⟨r,br⟩ := bo_exists w data (rc_null am_refl) hb
  obtain ⟨s,ms⟩ := bo_exists w data (rc_null am_refl) hm
  exact ⟨a,b,u,v,z,r,s,ha,ab,bm,first,mid,last,bk_next w sums ha ab first br mid,
    bk_next w sums hb bm mid ms last,(ag_rows w am_refl xy am_refl).mp
      (bk_next w data hb bm br mx ms)⟩

theorem bin_jump (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (ne : ¬ SameRow Q m e)
    (mx : F m x) : BInJump Q e o F m x :=
  (bin_jump_iff w data hm nm ne mx).mpr am_refl

#print axioms BInJump
#print axioms bin_jump_iff
#print axioms bin_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
