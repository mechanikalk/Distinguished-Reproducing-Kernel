import NativeOrbitReturnEntry

/-! Select the additive slide directly at the negative unit. A constant row already follows from the orbit equation, so there is no need for a two-sign formula. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {B : X → Prop}

theorem unit_shift_zero (p : Spine Q e f o) (sum : Plus Q e f e x o) :
    ShiftEntry Q e f o x e o := by
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1
  obtain ⟨_,m,me⟩ := p.axis_slide (show Radial Q e e from .inl rfl)
  obtain ⟨_,mv⟩ := m.total x
  have eq := p.incidence.single p.moves (shifted_increment p (slide_relation m) me rx mv) sum
  exact ⟨x,_,rx,fun _ _ => Iff.rfl,m,me,eq ▸ mv⟩

theorem incident_anchor (g : Expansion Q K e f o B) (row : ConstantRow K o e) :
    Anchor Q e := by
  obtain ⟨h,t,tick,stop,positive⟩ := g.path
  have p := g.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,neg⟩ := ops.solve p.origin (show Radial Q e e from .inl rfl) (zero_axis p.origin)
  have shift := (p.incidence.projective_plus p.moves _ _ _).mpr (ops.commute p.origin neg)
  have hit := (g.2.2.2 b e o).mpr ⟨h,t,o,tick,stop,unit_shift_zero p neg,positive.zero p⟩
  exact ⟨o,b,p.origin,shift.1,shift.2.2.2,g.2.1 b e ⟨o,e,hit,row⟩⟩

theorem OrbitSource.unsigned (h : OrbitSource K e f o) :
    Anchor (Links K) e ∧ Abelian (Links K) e f := by
  obtain ⟨w,site,sp⟩ := h.site
  obtain ⟨p,_,_,B,g⟩ := h
  have a : Expansion (Links K) K e f o B :=
    expand_at site (fun _ _ => Or.inl) p.1.populated
      (fun x y z => (g.read x y z).trans (path_evolve sp w B x y z))
  have anc := incident_anchor a w.1
  refine ⟨anc,?_⟩
  obtain ⟨_,v,_,_,_,hit⟩ := anc
  have used : LabelUse K e := ⟨o,e,w.1 e⟩
  apply a.order_at used hit
  intro u same
  have r : Variation K e f e u := .inl (.inr ⟨used,same⟩)
  exact ((Transport.links g.motion).edge (variation_self K e f v) r).mp hit

#print axioms unit_shift_zero
#print axioms incident_anchor
#print axioms OrbitSource.unsigned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
