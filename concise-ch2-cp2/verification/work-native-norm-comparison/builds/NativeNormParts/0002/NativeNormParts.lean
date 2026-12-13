import NativeNormSign

/-! Halve the scalar before taking the sum and difference with its
    adjoint. The turn identifies the skew component with a fixed scalar. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o i x : X}

theorem norm_parts (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (t : Basis.Turning Q e f i) (rx : Radial Q e x) :
    ∃ a b u, Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ Times Q e f i b u ∧ Plus Q e f a u x := by
  have g := m.panel.moves
  obtain ⟨_,ph,hh⟩ := pos_half m (pos_unit m)
  obtain ⟨_,hx⟩ := p.product (pos_axis m ph) rx
  have twice := p.right_dist hh hx hx (p.unit_left rx)
  obtain ⟨_,hy⟩ := adjoint_exists p (PencilMoves.product_axis hx)
  obtain ⟨_,add⟩ := g.sum_exists p.origin (PencilMoves.product_axis hx) hy.1
  obtain ⟨_,sub⟩ := g.solve p.origin hy.1 (PencilMoves.product_axis hx)
  obtain ⟨_,_,cb,_,_,bi⟩ := skew_match m.panel
    ((m.panel.star_iff _ _).mpr (adjoint_conjugate p anc hy))
    ((m.panel.minus_iff _ _ _).mpr sub) t
  exact ⟨_,_,_,hy.add p (hy.reverse p) add (g.commute p.origin add),
    (conjugate_iff p anc).mp ((m.panel.star_iff _ _).mp cb),
    m.panel.drawing_comm ((m.panel.times_iff _ _ _).mp bi),
    Direction.Gap.ungroup m.panel add sub twice⟩

#print axioms norm_parts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
