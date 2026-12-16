import NativeNormSample

/-! Take a sample accurate to one eighth of the requested squared radius.
Comparing its rational squared norm to one quarter either certifies the
radius or gives a positive rational gap above twice the error budget. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop} {e f i k r x a b h : X}

theorem norm_double_bound (m : Mobile Q e f i) (bd : Bound Q e f x b)
    (pb : Flow.Positive Q e b) (bb : Plus Q e f b b h) : Bound Q e f x h := by
  obtain ⟨no,p,u,v⟩ := m.panel.toPanel
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,_,nx,⟨_,ns⟩,gap⟩ := bd
  obtain ⟨_,sum⟩ := p.sum_exists ho (norm_output ns) (pos_axis m pb)
  exact ⟨_,_,nx,m.bootstrap.norms _ _ _ ⟨_,ns⟩ (pos_rep m pb) sum,p.regroup u v no gap sum bb⟩

theorem norm_ratio_cut (m : Mobile Q e f i) (nx : NormGraph Q e f x a)
    (pa : Origin Q a ∨ Flow.Positive Q e a) (ph : Flow.Positive Q e h) :
    Bound Q e f x h ∨ ∃ l, Flow.Positive Q e l ∧ Plus Q e f h l a := by
  obtain ⟨no,p,u,v⟩ := m.panel.toPanel
  obtain ⟨_,ho⟩ := m.tests.origin
  rcases pa with z|pa
  · exact .inl ⟨_,_,nx,pos_rep m ph,p.commute ho (p.plus_zero (pos_axis m ph) z)⟩
  obtain ⟨_,gap⟩ := p.solve ho (pos_axis m ph) (pos_axis m pa)
  rcases sr_pos_gap m ph pa gap with z|pos|⟨_,pl,neg⟩
  · have eq := p.single ho (p.plus_zero (pos_axis m ph) z) gap
    exact .inl (eq.symm ▸ bound_exact m nx)
  · exact .inr ⟨_,pos,gap⟩
  · obtain ⟨_,hz,op⟩ := (m.panel.opposite_iff _ _).mp neg
    exact .inl ⟨_,_,nx,pos_rep m pl,Direction.Gap.ungroup m.panel gap op
      (p.plus_zero (pos_axis m ph) hz)⟩

theorem norm_dichotomy (m : Mobile Q e f i) (t : Basis.Turning Q e f i)
    (vk : Basis.Visits Q e i k) (pos : Flow.Positive Q e r) :
    Bound Q e f k r ∨ ∃ s d a b, RatioPair Q e f i s ∧ Plus Q e f s d k ∧
      NormGraph Q e f s a ∧ Bound Q e f d b ∧ Flow.Positive Q e b ∧
      ∃ h l, Plus Q e f b b h ∧ Flow.Positive Q e l ∧ Plus Q e f h l a := by
  obtain ⟨_,pq,qq⟩ := pos_half m pos
  obtain ⟨h,ph,hh⟩ := pos_half m pq
  obtain ⟨b,pb,bb⟩ := pos_half m ph
  obtain ⟨s,d,pair,add,bd⟩ := norm_visit_sample m t vk pb
  obtain ⟨a,ns,pa⟩ := ratio_pair_norm m t pair
  rcases norm_ratio_cut m ns pa ph with bs|⟨l,pl,gap⟩
  · exact .inl (bound_sum m bs (norm_double_bound m bd pb bb) add hh qq)
  · exact .inr ⟨s,d,a,b,pair,add,ns,bd,pb,h,l,bb,pl,gap⟩

#print axioms norm_double_bound
#print axioms norm_ratio_cut
#print axioms norm_dichotomy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
