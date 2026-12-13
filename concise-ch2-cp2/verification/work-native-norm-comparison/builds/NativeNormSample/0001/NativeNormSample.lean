import NativeUnitBook

/-! A visit supplies a finite Gaussian sample at any positive radius. If the
multiplier is bounded we may choose a radius small enough to keep the
squared norm of the scaled error within half the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop} {e f i g k r : X}

theorem norm_visit_finite (m : Mobile Q e f i) (t : Basis.Turning Q e f i)
    (vk : Basis.Visits Q e i k) : Continuity.Finite Q e f k := by
  obtain ⟨_,run,live⟩ := vk
  exact param_finite m t (.inl run) (fun _ h => map_live_term live h)

theorem norm_visit_sample (m : Mobile Q e f i) (t : Basis.Turning Q e f i)
    (vk : Basis.Visits Q e i k) (pr : Flow.Positive Q e r) :
    ∃ s d, RatioPair Q e f i s ∧ Plus Q e f s d k ∧ Bound Q e f d r := by
  obtain ⟨_,⟨⟨_,_,_,_,read⟩,_,lim⟩,live⟩ := vk
  obtain ⟨j,mj,test⟩ := take_sample m (at_end lim pr)
  obtain ⟨s,us⟩ := map_live_term live mj
  obtain ⟨_,_,v⟩ := (read j s).mp us
  have hs := site_iff_expr.mpr ⟨_,v⟩
  obtain ⟨d,add,b⟩ := (ball_iff m (finite_axis (site_finite m t hs)) pr).mp
    (ball_reverse m pr (test s us))
  exact ⟨s,d,site_ratio_pair m t hs,add,b⟩

theorem norm_sample (m : Mobile Q e f i) (t : Basis.Turning Q e f i) (g k : X)
    (fg : Continuity.Finite Q e f g) (vk : Basis.Visits Q e i k) :
    ∃ s d w a, RatioPair Q e f i s ∧ Plus Q e f s d k ∧ Times Q e f g d w ∧
      Bound Q e f w a ∧ Flow.Positive Q e a ∧ Plus Q e f a a e := by
  have rg := finite_axis fg
  obtain ⟨_,pb,bg⟩ := fg
  obtain ⟨a,pa,half⟩ := pos_half m (pos_unit m)
  obtain ⟨_,pr,br⟩ := pos_div m pb pa
  obtain ⟨s,d,hs,sd,bd⟩ := norm_visit_sample m t vk pr
  have rd := ((m.panel.plus_iff _ _ _).mpr sd).2.1
  obtain ⟨w,gd⟩ := m.panel.moves.product_exists m.panel.reflection m.panel.projection rg rd
  exact ⟨s,d,w,a,hs,sd,gd,bound_mul m bg bd gd br,pa,half⟩

#print axioms norm_visit_finite
#print axioms norm_visit_sample
#print axioms norm_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
