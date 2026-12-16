import NativeNormDichotomy
import NativeNormLower

/-! A finite sample at squared radius r/2 locates the true squared norm
relative to r and 8r. The separating threshold for the sample is 3r. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop} {e f o i k u r h a b : X}

theorem norm_bound_le (p : Spine Q e f o) (anc : Anchor Q e)
    (nk : NormGraph Q e f k u) (bk : Bound Q e f k b) : NormBelow Q e f u b := by
  obtain ⟨_,ck,mk⟩ := nk
  obtain ⟨_,_,⟨_,cv,mv⟩,rep,add⟩ := bk
  obtain rfl := conjugate_unique p anc ck cv
  exact ⟨_,norm_represented p anc rep,p.incidence.rays.single mv mk ▸ add⟩

theorem norm_scale (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (t : Basis.Turning Q e f i) (vk : Basis.Visits Q e i k) (nk : NormGraph Q e f k u)
    (pr : Flow.Positive Q e r) (r2 : Plus Q e f r r h) (r4 : Plus Q e f h h a)
    (r8 : Plus Q e f a a b) : NormBelow Q e f u b ∨ NormBelow Q e f r u := by
  have j := m.panel.moves
  obtain ⟨_,r3⟩ := j.sum_exists p.origin r2.1 (pos_axis m pr)
  have p3 := pos_add m (pos_add m pr pr r2) pr r3
  obtain ⟨_,pv,v2⟩ := pos_half m pr
  obtain ⟨_,_,pair,add,bd⟩ := norm_visit_sample m t vk pv
  obtain ⟨_,ns,pa⟩ := ratio_pair_norm m t pair
  rcases norm_ratio_cut m ns pa p3 with bs|⟨_,pg,gap⟩
  · have end4 := Direction.Gap.ungroup m.panel r3 r2 r4
    exact .inl (norm_bound_le p anc nk
      (bound_sum m bs (norm_double_bound m bd pv v2) add end4 r8))
  · obtain ⟨_,pw,ww⟩ := pos_half m pg
    obtain ⟨_,rw⟩ := j.sum_exists p.origin (pos_axis m pr) (pos_axis m pw)
    obtain ⟨_,hg⟩ := j.sum_exists p.origin r2.1 (pos_axis m pg)
    have half := Direction.Interpolation.crossed m.panel r2 ww rw rw hg
    have ag := add_chain p (j.commute p.origin r3) hg gap
    exact .inr (norm_trans p anc ⟨_,norm_represented p anc (pos_rep m pw),rw⟩
      (norm_lower p anc m add ns bd v2 ag nk half))

#print axioms norm_bound_le
#print axioms norm_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
