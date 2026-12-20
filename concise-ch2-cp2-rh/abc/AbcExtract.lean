import AbcWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n m l : X}

/-- For l = m + 1, extract an lth power until every remaining prime
    occurs at most m times. The multiplicity of p in the removed power
    is l, so the quotient is strictly smaller even when m is zero. -/
theorem abc_extract (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l) :
    ∃ q d u, rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
      rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ rpow_at Q e o q l u ∧
      am_mul Q e o u d n ∧ AbcCap Q e o d m := by
  have hl := rc_succ hm ml
  refine row_count_descent w (fun x => (¬ SameRow Q x o) →
    ∃ q d u, rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
      rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ rpow_at Q e o q l u ∧
      am_mul Q e o u d x ∧ AbcCap Q e o d m) ?_ hn nn
  intro x hx ih nx
  rcases abc_cap_cases w hx nx hm with cap|⟨p,j,hp,tj,g,hg,ng,mg⟩
  · have el : rpow_at Q e o e l e :=
      hl (fun a => rpow_at Q e o e a e)
        (fun _ ao => rpow_null (cd_axis w (count_one w)) ao am_refl)
        (fun _ _ prev step => rpow_succ prev step am_one_left)
    exact ⟨e,x,e,count_one w,am_one_live w,hx,nx,el,am_one_left,cap⟩
  obtain ⟨a,ha,ag⟩ := (rc_cases hg).resolve_left ng
  obtain ⟨b,la⟩ := (an_group w).reversible.toProbeSum.total l a
  have bj := (an_group w).single (az_rotate w ml (an_swap w ag) la) mg
  have lj : Within Q e o l j := ⟨a,ha,(ag_rows w am_refl am_refl bj).mp la⟩
  obtain ⟨s,pl,hs,_,_⟩ := abc_power w hp.1 hp.2.1 hl
  obtain ⟨y,hy,sy⟩ := (multiplicity_power_test w hp tj pl).mpr lj
  have se : ¬ SameRow Q s e := fun h =>
    roc_live w hm ml (tally_unit w ((multiplicity_power w hp pl p).1 am_refl) h)
  have yx := cd_drop w hy hs nx (aq_comm w sy (cd_axis w hy)) se
  have ny := fun yo => nx ((am_zero w sy).mpr (.inr yo))
  obtain ⟨q,d,u,hq,nq,hd,nd,ql,ud,cap⟩ := ih y hy yx ny
  obtain ⟨r,hr,pq⟩ := cd_mul w hp.1 hq
  obtain ⟨v,_,su⟩ := cd_mul w hs (abc_power_count w hq ql)
  exact ⟨r,d,v,hr,aq_live w pq hp.2.1 nq,hd,nd,
    (rpow_product w pq pl ql).mpr su,am_compose w su ud sy,cap⟩

#print axioms abc_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
