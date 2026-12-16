import NativeGenerationShape
import NativeGenerationProbes

/-! Read the calibration line in the signed form coordinate. For the
reciprocal table the origin maps to itself, and on nonzero labels inversion
is its own inverse. The tests below concern only entries on this line. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Plus)
open PencilMoves (signed_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f i x y z a t u v w : X} {s : Bool}

def LineAxis (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ a z, Radial Q e a → K a e z → Radial Q e z

def ReadLabel (Q : X → X → Prop) (e : X) (b : Bool) (t z : X) :=
  if b then t=z else (Origin Q t ∧ Origin Q z) ∨ Projective.inverse Q e t z

def Chart (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (b : Bool) (x t : X) :=
  ∃ a z, Radial Q e a ∧ Projective.form Q e b a e x ∧ K a e z ∧ ReadLabel Q e b t z

variable (p : ReciprocalPanel Q e f i)
include p

theorem scale_axis (test : ScaleTest Q e K s) : LineAxis Q e K := by
  intro a z ra entry
  obtain ⟨_,r,_,one⟩ := p.dual_value s a e
  exact (one z (test a z ra entry)).symm ▸ r

theorem read_reverse (v : ReadLabel Q e s t z) : ReadLabel Q e s z t := by
  cases s
  · exact Or.elim v (fun g => .inl ⟨g.2,g.1⟩)
      (fun inv => .inr ((p.inverse_iff _ _).mpr (p.drawing_comm ((p.inverse_iff _ _).mp inv))))
  · exact Eq.symm v

theorem read_value (b : Bool) (rt : Radial Q e t) : AxisValue Q e (ReadLabel Q e b t) := by
  cases b
  · exact p.reciprocal_value rt
  · exact ⟨t,rt,rfl,fun _ g => Eq.symm g⟩

theorem read_single (rz : Radial Q e z) (g : ReadLabel Q e s t z)
    (h : ReadLabel Q e s u z) : t=u := by
  obtain ⟨_,_,_,one⟩ := read_value p s rz
  exact (one _ (read_reverse p g)).trans (one _ (read_reverse p h)).symm

theorem chart_form (b : Bool) (rx : Radial Q e x) :
    ∃ a, Radial Q e a ∧ Projective.form Q e b a e x := by
  obtain ⟨_,m,h,_⟩ := p.toPanel
  obtain ⟨_,ho⟩ := h.origin
  cases b
  · obtain ⟨a,add⟩ := m.solve ho rx (b:=e) (.inl rfl)
    have ra := ((m.vertical ho).mpr add).axes.2.1
    exact ⟨a,ra,(p.form_iff _ _ _ _).mpr
      ⟨a,Direction.pair_first p (m.on_axis ra ho),m.commute ho add⟩⟩
  · obtain ⟨a,add⟩ := m.solve ho (.inl rfl) rx
    have ra := ((m.vertical ho).mpr add).axes.2.1
    exact ⟨a,ra,(p.form_iff _ _ _ _).mpr
      ⟨a,Direction.pair_first p (m.on_axis ra ho),add⟩⟩

private theorem chart_form_unique (ra : Radial Q e a) (ru : Radial Q e u)
    (g : Projective.form Q e s a e x) (k : Projective.form Q e s u e x) : a=u := by
  obtain ⟨_,m,h,pr⟩ := p.toPanel
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,pa,ga⟩ := (p.form_iff _ _ _ _).mp g
  obtain ⟨_,pu,gu⟩ := (p.form_iff _ _ _ _).mp k
  obtain rfl := m.pairing_unique h pr pa (Direction.pair_first p (m.on_axis ra ho))
  obtain rfl := m.pairing_unique h pr pu (Direction.pair_first p (m.on_axis ru ho))
  cases s
  · exact m.cancel ho (m.commute ho ga) (m.commute ho gu)
  · exact m.cancel ho ga gu

theorem chart_line (ra : Radial Q e a) (g : Projective.form Q e s a e x) :
    Chart Q e K s x t ↔ ∃ z, K a e z ∧ ReadLabel Q e s t z := by
  constructor
  · rintro ⟨u,z,ru,h,entry,v⟩
    exact ⟨z,(chart_form_unique p ru ra h g) ▸ entry,v⟩
  · exact fun ⟨z,entry,v⟩ => ⟨a,z,ra,g,entry,v⟩

private theorem chart_dual (g : Projective.form Q e s a e x) :
    Dual Q e s a e z ↔ ∃ t, Cube Q e x t ∧ ReadLabel Q e s t z := by
  constructor
  · rintro ⟨_,h,v⟩
    obtain rfl := p.moves.form_unique p.reflection p.projection
      ((p.form_iff _ _ _ _).mp h) ((p.form_iff _ _ _ _).mp g)
    cases s
    · exact v
    · exact ⟨z,v,rfl⟩
  · rintro ⟨t,c,r⟩
    refine ⟨x,g,?_⟩
    cases s
    · exact ⟨t,c,r⟩
    · exact (show t=z from r) ▸ c
