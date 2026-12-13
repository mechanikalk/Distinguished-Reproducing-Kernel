import NativeNormLocate

/-! For each compact reading from the origin, compare quadrance and spread or certify their closeness. At one separated source, failure of both strict regions characterizes unit contact. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

def RegionChoice (Q : X → X → Prop) (x : X) :=
  UnitInterior Q x ∨ ContactUnit Q x ∨ UnitExterior Q x

def RegionProbe (Q : X → X → Prop) (e x q t : X) :=
  ∀ r, Flow.Positive Q e r → RegionChoice Q x ∨ Flow.Ball Q e t q r

variable (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
variable (turn : Basis.Turning Q e f i) (cov : Basis.Coverage Q e i)
include p anc m

theorem norm_to_region (g : Projective.metric Q e true o x q t) (cmp : Compares Q e q t) :
    RegionChoice Q x := by
  obtain ⟨inside,edge,_,outside⟩ := unit_placement p anc m.panel.drawing_comm g
  rcases contact_split p anc x with b|nb
  · exact .inr (.inl b)
  have ne := (not_congr edge).mp nb
  rcases cmp with l|r
  · exact .inl (inside.mpr ⟨l,ne⟩)
  · exact .inr (.inr (outside.mpr ⟨r,ne⟩))

theorem norm_ratio_region (g : Projective.metric Q e true o x q t)
    (rq : SignedRatio Q e q) (rt : SignedRatio Q e t) : RegionChoice Q x :=
  norm_to_region p anc m g (norm_signed_compare p anc m rq rt)

include turn cov
theorem norm_region_probe (g : Projective.metric Q e true o x q t) : RegionProbe Q e x q t :=
  fun r pr => (norm_compact_probes p anc m turn cov g r pr).imp (norm_to_region p anc m g) id

theorem norm_region_apart (g : Projective.metric Q e true o x q t)
    (pr : Flow.Positive Q e r) (apart : ¬ Flow.Ball Q e t q r) :
    UnitInterior Q x ∨ UnitExterior Q x := by
  rcases (norm_region_probe p anc m turn cov g r pr).resolve_right apart with l|eq|h
  · exact .inl l
  · have contact := (unit_placement p anc m.panel.drawing_comm g).2.1
    exact False.elim (apart (.inl (contact.mp eq).symm))
  · exact .inr h

theorem norm_region_dense (sep : Continuity.Separated Q e f) (x : X) :
    ¬ ¬ RegionChoice Q x := by
  obtain ⟨_,_,g,_⟩ := (signed_domains p anc o x).1
  obtain ⟨sq,st,_⟩ := norm_compact p anc m.panel.drawing_comm g
  have h := norm_probe_unique p anc m sep (norm_square_fixed p sq).1 (norm_square_fixed p st).1
    (norm_compact_probes p anc m turn cov g)
  exact fun no => h (fun cmp => no (norm_to_region p anc m g cmp))

theorem norm_contact_exact (sep : Continuity.Separated Q e f) (x : X) :
    ContactUnit Q x ↔ ¬ UnitInterior Q x ∧ ¬ UnitExterior Q x := by
  constructor
  · exact fun h => ⟨fun v => unit_no_contact p anc v h,fun v => v.2 h⟩
  rintro ⟨l,r⟩
  rcases contact_split p anc x with b|nb
  · exact b
  exact False.elim (norm_region_dense p anc m turn cov sep x (fun h =>
    h.elim l (fun k => k.elim nb r)))

#print axioms RegionChoice
#print axioms RegionProbe
#print axioms norm_to_region
#print axioms norm_ratio_region
#print axioms norm_region_probe
#print axioms norm_region_apart
#print axioms norm_region_dense
#print axioms norm_contact_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
