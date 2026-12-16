import CentreBase

/-! Both tables use the same sum of two products with the adjoints on the
right. The partner takes the reciprocal of the cube wherever it is nonzero
and returns the origin at zero. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Grid Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o x y a b c d : X}

theorem pairing_cells (p : Spine Q e f o) (gx : Grid Q e f a b x)
    (gy : Grid Q e f c d y) (t : X) :
    Projective.pairing Q e x y t ↔ ∃ c' d' u v,
      Adjoint Q e f c c' ∧ Adjoint Q e f d d' ∧
      Times Q e f a c' u ∧ Times Q e f b d' v ∧ Plus Q e f u v t := by
  constructor
  · intro h
    obtain ⟨_,cc⟩ := adjoint_exists p gy.1
    obtain ⟨_,dd⟩ := adjoint_exists p gy.2.1
    obtain ⟨_,ac⟩ := p.product gx.1 cc.1
    obtain ⟨_,bd⟩ := p.product gx.2.1 dd.1
    obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
      (product_axis ac) (product_axis bd)
    have eq := pair_unique p (pair_grid p gx gy cc dd ac bd sum) h
    exact ⟨_,_,_,_,cc,dd,ac,bd,eq ▸ sum⟩
  rintro ⟨_,_,_,_,cc,dd,ac,bd,sum⟩
  exact pair_grid p gx gy cc dd ac bd sum

theorem formula_readout (p : Spine Q e f o)
    (gx : Grid Q e f a b x) (gy : Grid Q e f c d y) (z : X) :
    Dual Q e true x y z ↔ ∃ c' d' u v t s w,
      Adjoint Q e f c c' ∧ Adjoint Q e f d d' ∧
      Times Q e f a c' u ∧ Times Q e f b d' v ∧ Plus Q e f u v t ∧
      Plus Q e f e t s ∧ Times Q e f s s w ∧ Times Q e f w s z := by
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  constructor
  · rintro ⟨s,⟨t,pair,shift⟩,w,sq,cube⟩
    obtain ⟨_,_,_,_,cc,dd,ac,bd,sum⟩ := (pairing_cells p gx gy t).mp pair
    exact ⟨_,_,_,_,t,s,w,cc,dd,ac,bd,sum,(add _ _ _).mp shift,
      (mul _ _ _).mp sq,(mul _ _ _).mp cube⟩
  rintro ⟨_,_,_,_,t,s,w,cc,dd,ac,bd,sum,shift,sq,cube⟩
  exact ⟨s,⟨t,pair_grid p gx gy cc dd ac bd sum,(add _ _ _).mpr shift⟩,
    w,(mul _ _ _).mpr sq,(mul _ _ _).mpr cube⟩

theorem compact_cells (r : ReturnsAt K e f o) (gx : Grid (Links K) e f a b x)
    (gy : Grid (Links K) e f c d y) (z : X) :
    K x y z ↔ ∃ c' d' u v t s w,
      Adjoint (Links K) e f c c' ∧ Adjoint (Links K) e f d d' ∧
      Times (Links K) e f a c' u ∧ Times (Links K) e f b d' v ∧
      Plus (Links K) e f u v t ∧ Plus (Links K) e f e t s ∧
      Times (Links K) e f s s w ∧ Times (Links K) e f w s z := by
  exact (exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl) x y z).trans
    (formula_readout r.spine gx gy z)

theorem partner_cells (h : OrbitSource K e f o) (gx : Grid (Links K) e f a b x)
    (gy : Grid (Links K) e f c d y) (z : X) :
    HeightPartner K x y z ↔ ∃ c' d' u v t s w q,
      Adjoint (Links K) e f c c' ∧ Adjoint (Links K) e f d d' ∧
      Times (Links K) e f a c' u ∧ Times (Links K) e f b d' v ∧
      Plus (Links K) e f u v t ∧ Plus (Links K) e f t s e ∧
      Times (Links K) e f s s w ∧ Times (Links K) e f w s q ∧
      ((Origin (Links K) q ∧ Origin (Links K) z) ∨ Times (Links K) e f q z e) := by
  have p := h.site.2.2
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  apply (h.height_negative x y z).trans
  constructor
  · rintro ⟨s,⟨t,pair,shift⟩,q,⟨w,sq,cube⟩,inv⟩
    obtain ⟨_,_,_,_,cc,dd,ac,bd,sum⟩ := (pairing_cells p gx gy t).mp pair
    exact ⟨_,_,_,_,t,s,w,q,cc,dd,ac,bd,sum,(add _ _ _).mp shift,
      (mul _ _ _).mp sq,(mul _ _ _).mp cube,inv.imp_right (mul q z e).mp⟩
  rintro ⟨_,_,_,_,t,s,w,q,cc,dd,ac,bd,sum,shift,sq,cube,inv⟩
  exact ⟨s,⟨t,pair_grid p gx gy cc dd ac bd sum,(add _ _ _).mpr shift⟩,
    q,⟨w,(mul _ _ _).mpr sq,(mul _ _ _).mpr cube⟩,inv.imp_right (mul q z e).mpr⟩

#print axioms pairing_cells
#print axioms formula_readout
#print axioms compact_cells
#print axioms partner_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
