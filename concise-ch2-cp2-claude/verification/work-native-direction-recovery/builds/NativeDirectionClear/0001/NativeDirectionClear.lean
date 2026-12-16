import NativeDirectionIncidence

/-! If a point on the scalar line were incident to itself, its norm
would be minus the unit. Multiplication by the point one plus i doubles
this norm and supplies an incident diagonal in the unit column. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Conjugate Origin Pairing Radial Same)
variable {X : Type} {Q : X → X → Prop} {e f i x y a : X}
variable (p : ReciprocalPanel Q e f i)
include p

theorem clear_from_column (turn : Basis.Turning Q e f i)
    (test : ∀ x, Same Q e e x → ¬ Q x x) (x : X) (rx : Radial Q e x) : ¬ Q x x := by
  intro loop
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,nx⟩ := Basis.norm_axis p rx
  obtain ⟨_,hz,neg⟩ := (p.toPanel.edge (Basis.radial_pair p ho nx)).mp loop
  have ce := m.conj_unit r
  have ee := m.one_times ce.1
  have ne : NormGraph Q e f e e := ⟨e,ce,ee⟩
  obtain ⟨_,ci,_⟩ := turn.imag_unit
  obtain ⟨u,sum⟩ := m.sum_exists ho ce.1 ci.1
  obtain ⟨_,two⟩ := m.sum_exists ho ce.1 ce.1
  have nu := turn.imag_norm ce ce (m.times_one r ci.1) sum ee ee two
  obtain ⟨v,prod⟩ := m.product_exists r s rx sum.1
  obtain ⟨_,nv⟩ := Basis.norm_axis p (PencilMoves.product_axis prod)
  have pair := Basis.norm_product p nx nu nv prod
  have ae := m.times_one r (norm_output nx)
  have twice := m.left_dist r s p.no_box two ae ae pair
  have inc := m.regroup r s p.no_box neg twice (m.commute hz (m.plus_zero (norm_output nx) hz))
  obtain ⟨y,g⟩ := m.make e v ce.1 (norm_input nv)
  exact test y g.2.2.1 ((p.toPanel.edge (Basis.grid_pair p g ne nv inc)).mpr ⟨_,hz,neg⟩)

theorem fixed_diagonal (s : Bool) (g : Projective.form Q e s x x a) :
    Conjugate Q e f a a :=
  p.fixed_form ((p.form_iff _ _ _ _).mp g)

theorem form_cancel (s : Bool) (g : Projective.form Q e s x x a)
    (h : Projective.form Q e s y y a) :
    ∃ t, Pairing Q e f x x t ∧ Pairing Q e f y y t := by
  obtain ⟨t,px,sx⟩ := (p.form_iff _ _ _ _).mp g
  obtain ⟨u,py,sy⟩ := (p.form_iff _ _ _ _).mp h
  obtain ⟨_,ho⟩ := p.reflection.origin
  have eq : u=t := by
    cases s
    · exact p.moves.cancel ho (p.moves.commute ho sy) (p.moves.commute ho sx)
    · exact p.moves.cancel ho sy sx
  exact ⟨t,px,eq ▸ py⟩

#print axioms clear_from_column
#print axioms fixed_diagonal
#print axioms form_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
