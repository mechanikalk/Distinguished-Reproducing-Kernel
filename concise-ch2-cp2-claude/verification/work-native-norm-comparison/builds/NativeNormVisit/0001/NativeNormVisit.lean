import NativeNormDichotomy
import NativeNormGap
import NativeNormSign

/-! At each positive resolution a finite self-adjoint scalar has a witnessed sign or falls within the given tolerance of zero. The polar contact can put the visit on either side. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

open NativeIncidencePlane (Opposite Inverse)
open PencilMoves (zero_axis product_axis)
variable (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
include p anc m

theorem norm_visit_cut (t : Basis.Turning Q e f i)
    (hk : Adjoint Q e f k k) (vk : Basis.Visits Q e i k) (pr : Flow.Positive Q e r) :
    NormSign Q e f k ∨ Bound Q e f k r := by
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  rcases norm_dichotomy m t vk pr with h|⟨s,d,a,b,pair,add,⟨y,sy,n⟩,bd,pb,h,l,bb,pl,gap⟩
  · exact .inr h
  obtain ⟨_,_,hd,nd,le⟩ := norm_bound p anc c bd
  have hs := (conjugate_iff p anc).mp sy
  obtain ⟨_,tr⟩ := m.panel.moves.sum_exists p.origin hs.radial hs.1
  have top : NormBelow Q e f h a := ⟨_,norm_represented p anc (pos_rep m pl),gap⟩
  obtain ⟨_,mul,sq,nz⟩ := norm_gap p anc c hk hs hd add nd (c n) le
    (norm_represented p anc (pos_rep m pb)) (pos_nonzero m pb) bb top tr
  exact .inl (norm_multiplier p anc c m (norm_ratio_trace p anc m t pair hs tr) mul sq nz)

omit anc p in
theorem norm_opposite_finite (fx : Continuity.Finite Q e f x) (op : Opposite Q e f x y) :
    Continuity.Finite Q e f y := by
  obtain ⟨_,pos,b⟩ := fx
  exact ⟨_,pos,bound_opp m b op⟩

omit anc in
theorem norm_gap_finite (fx : Continuity.Finite Q e f x) (fy : Continuity.Finite Q e f y)
    (s : Plus Q e f x k y) : Continuity.Finite Q e f k := by
  have j := m.panel.moves
  obtain ⟨z,neg⟩ := j.solve p.origin ((m.panel.plus_iff _ _ _).mpr s).1 (zero_axis p.origin)
  have h := j.commute p.origin (Direction.Gap.ungroup m.panel (j.commute p.origin s) neg
    (j.plus_zero ((m.panel.plus_iff _ _ _).mpr s).2.1 p.origin))
  exact finite_add m (norm_opposite_finite m fx ⟨_,p.origin,neg⟩) fy h

theorem norm_mate (hx : Adjoint Q e f x x) (live : ¬ Origin Q x) :
    ∃ y k, Opposite Q e f x y ∧ Adjoint Q e f y y ∧ Inverse Q e f y k ∧ Q x k := by
  have j := m.panel.moves
  obtain ⟨y,neg⟩ := j.solve p.origin hx.1 (zero_axis p.origin)
  have ny : ¬ Origin Q y := fun z => live (((norm_equal p neg).mpr z).symm ▸ p.origin)
  have hy := norm_fixed_gap p hx (adjoint_zero p) neg
  obtain ⟨k,rk,_,yk,ky,_⟩ := p.two_sided_inverse hy.1 ny
  obtain ⟨_,kx⟩ := p.product rk hx.1
  exact ⟨_,_,⟨o,p.origin,neg⟩,hy,yk,(hx.at_unit p kx).mpr
    ((anchor_edge p.incidence p.moves anc (product_axis kx)).mpr
      ⟨o,p.origin,j.commute p.origin (p.left_dist neg kx ky (p.times_zero_right rk))⟩)⟩

theorem norm_finite_cut (t : Basis.Turning Q e f i) (cov : Basis.Coverage Q e i)
    (hx : Adjoint Q e f x x) (fx : Continuity.Finite Q e f x) (pr : Flow.Positive Q e r) :
    NormSign Q e f x ∨ Bound Q e f x r := by
  rcases p.split hx.1 with z|nz
  · exact .inl (norm_zero p z)
  obtain ⟨y,k,op,hy,yk,hit⟩ := norm_mate p anc m hx nz
  rcases cov x k hx.1 (product_axes yk).2 hit with v|v
  · exact norm_visit_cut p anc m t hx v pr
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  rcases norm_bounded_sign p anc c m t hy yk (norm_opposite_finite m fx op) v with s|⟨_,h,s⟩
  · exact .inl (.inr ⟨_,op,s⟩)
  · exact .inl (.inl (sr_opp_unique m h (sr_opp_flip m op) ▸ s))

#print axioms norm_visit_cut
#print axioms norm_opposite_finite
#print axioms norm_gap_finite
#print axioms norm_mate
#print axioms norm_finite_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
