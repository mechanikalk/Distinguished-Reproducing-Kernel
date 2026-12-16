import NativeNormVisit

/-! At any positive rational offset d, the self-adjoint errors g
sufficiently near zero have a live represented difference d − g.
Normalize by d, apply the half-unit estimate, and remove 2/d. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop} {e f o i d : X}

theorem norm_offset (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (pd : Flow.Positive Q e d) :
    ∃ r, Flow.Positive Q e r ∧ ∀ {g u}, Adjoint Q e f g g → Bound Q e f g r →
      Plus Q e f g u d → SquareValue Q e f u ∧ ¬ Origin Q u := by
  have j := m.panel.moves
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  obtain ⟨_,pk,dk⟩ := pos_div m pd (pos_unit m)
  have ck := sr_pos_fixed m pk
  have hk := (conjugate_iff p anc).mp ck
  have hd := (conjugate_iff p anc).mp (sr_pos_fixed m pd)
  obtain ⟨_,kk⟩ := p.product hk.1 hk.1
  obtain ⟨_,ph,hh⟩ := pos_half m (pos_unit m)
  obtain ⟨_,pr,scale⟩ := pos_div m (pos_mul m pk pk kk) ph
  refine ⟨_,pr,?_⟩
  intro g u hg bg add
  have hu := norm_fixed_gap p hg hd add
  obtain ⟨_,kg⟩ := p.product hk.1 hg.1
  obtain ⟨_,ku⟩ := p.product hk.1 hu.1
  obtain ⟨_,_,hw,nw,le⟩ := norm_bound p anc c
    (bound_mul m (bound_exact m ⟨_,ck,kk⟩) bg kg scale)
  have sum := j.commute p.origin (p.left_dist add kg ku (c dk))
  obtain ⟨_,tr,sq,nz⟩ := norm_trace p anc (hk.product p hu ku (c ku)) hw sum nw le
    (norm_represented p anc (pos_rep m ph)) (pos_nonzero m ph) hh
  obtain ⟨_,twice⟩ := j.sum_exists p.origin hk.1 hk.1
  have pos := pos_add m pk pk twice
  obtain ⟨_,prod⟩ := p.product twice.1 hu.1
  have eq := j.single p.origin (p.right_dist twice ku ku prod) tr
  have mul := eq ▸ prod
  exact ⟨square_remove p (unit_central c) (norm_represented p anc (pos_rep m pos))
    (pos_nonzero m pos) mul sq,(j.factors_nonzero m.panel.reflection m.panel.projection mul nz).2⟩

#print axioms norm_offset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
