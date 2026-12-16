import NativeIntrinsicBitsValue

/-! Read zero by the empty incidence row and one by a single diagonal entry there. Neither test selects a frame. -/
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

def AtUnit (K : X → X → X → Prop) (x : X) := ∃ z, Origin (Links K) z ∧ K z z x

def AtBit (K : X → X → X → Prop) (x : X) := Origin (Links K) x ∨ AtUnit K x

def ReadsBit (K : X → X → X → Prop) (P : Prop) (x : X) := AtBit K x ∧ (P ↔ AtUnit K x)

theorem diagonal_label (p : Spine Q e f o) {B : X → Prop} (g : Expansion Q K e f o B)
    (k : K o o x) : CoLabel K e x := by
  obtain ⟨_,_,b,_,_,entry,run⟩ := (g.2.2.2 o o x).mp k
  obtain ⟨_,m,me⟩ := p.axis_slide (show Radial Q e e from .inl rfl)
  have empty {y z : X} : SameProbes Q o y o z :=
    fun _ _ => ⟨fun ⟨_,_,h⟩ => (p.origin _ h).elim,fun ⟨_,_,h⟩ => (p.origin _ h).elim⟩
  have be := entry_unique p entry (show ShiftEntry Q e f o o o e from
    ⟨o,_,zero_axis p.origin,empty,m,me,me⟩)
  subst b
  exact g.profile (run (fun u _ => PanelMove Q e f o e e u e)
    (panel_left p (p.unit_left (show Radial Q e e from .inl rfl)))
    (fun _ _ _ _ prev next _ => panel_trans p prev next))

theorem OrbitSource.unit_only (s : OrbitSource K e f o) (x : X) : AtUnit K x ↔ x=e := by
  obtain ⟨w,site,p⟩ := s.site
  refine ⟨?_,fun eq => ⟨o,p.origin,eq.symm ▸ w.1 o⟩⟩
  rintro ⟨z,hz,k⟩
  have eq := p.pin hz
  subst z
  obtain ⟨a,_,_,B,g⟩ := s
  have d : Expansion (Links K) K e f o B := expand_at site (fun _ _ => Or.inl) a.1.populated
    (fun u v t => (g.read u v t).trans (path_evolve p w B u v t))
  have r : Variation K e f e x := .inl (.inr ⟨⟨o,o,w.1 o⟩,diagonal_label p d k⟩)
  exact p.axis (.inl rfl) (fun t =>
    ((Transport.links g.motion).edge r (variation_self K e f t)).symm)

theorem OrbitSource.chart_marks (s : OrbitSource K e f o) (r : OrbitSource K a b k) :
    k=o ∧ a=e :=
  ⟨s.site.2.2.pin r.site.2.2.origin,(s.unit_only a).mp ((r.unit_only a).mpr rfl)⟩

theorem OrbitSource.bit_only (s : OrbitSource K e f o) (x : X) :
    AtBit K x ↔ StripBit (Links K) e f x :=
  (or_congr ⟨s.site.2.2.pin,fun eq => eq.symm ▸ s.site.2.2.origin⟩
    (s.unit_only x)).trans (s.bits.2.1 x).symm

theorem OrbitSource.read_bit (s : OrbitSource K e f o) (P : Prop) (x : X) :
    ReadsBit K P x ↔ BitValue (Links K) e f P x :=
  and_congr (s.bit_only x) ⟨fun h => h.trans (s.unit_only x),
    fun h => h.trans (s.unit_only x).symm⟩

#print axioms AtUnit
#print axioms AtBit
#print axioms ReadsBit
#print axioms diagonal_label
#print axioms OrbitSource.unit_only
#print axioms OrbitSource.chart_marks
#print axioms OrbitSource.bit_only
#print axioms OrbitSource.read_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
