import NativeTableResponseBase

/-! Dilation hits compare the full axial pairing. A live pairing has an
actual hit when the unit contact is present. The silence test here refers
to all dilations of the second point. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Plus Times)
open Projective (Mark)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w t : X}
variable {a b u v : X} {D : X → X → Prop}

theorem probe_at (g : Projective.pairing Q e x y a) (d : Dilation Q D) (dt : D e t) :
    ProbeHit Q D x y ↔ Q a t := by
  have test {w} (dw : D y w) := g.2 t w ⟨d.ray dt,D,w,d,dt,dw,fun _ => Iff.rfl⟩
  refine ⟨fun ⟨_,dw,hit⟩ => (test dw).mpr hit,fun hit => ?_⟩
  obtain ⟨_,dw⟩ := d.total y
  exact ⟨_,dw,(test dw).mp hit⟩

variable (p : Spine Q e f o)
include p

theorem probe_unit (rx : Radial Q e x) : Projective.pairing Q e x e x := p.unit_pair rx

theorem probe_equal (g : Projective.pairing Q e x y a) (j : Projective.pairing Q e u v b) :
    SameProbes Q x y u v ↔ a=b := by
  constructor
  · intro same
    apply p.axis_unique g.1 j.1
    intro t rt
    obtain ⟨D,d,dt⟩ := p.moves.dilations t rt
    exact (probe_at g d dt).symm.trans ((same D d).trans (probe_at j d dt))
  · rintro rfl D d
    obtain ⟨_,dt⟩ := d.total e
    exact (probe_at g d dt).trans (probe_at j d dt).symm

theorem probe_pair (same : SameProbes Q x y u v) (z : X) :
    Projective.pairing Q e x y z ↔ Projective.pairing Q e u v z := by
  obtain ⟨_,_,g,t⟩ := pair_value p x y
  obtain ⟨_,_,j,r⟩ := pair_value p u v
  obtain rfl := (probe_equal p g j).mp same
  exact ⟨fun h => (t z h).symm ▸ j,fun h => (r z h).symm ▸ g⟩

theorem dual_probes (s : Bool) (k : Agree K (Dual Q e s)) : PreservesProbes Q K := by
  intro x y u v same z
  refine (k x y z).trans (Iff.trans ?_ (k u v z).symm)
  exact exists_congr fun _ => and_congr
    (exists_congr fun _ => and_congr (probe_pair p same _) Iff.rfl) Iff.rfl

theorem common_probes (h : CommonHit Q x y u v) : SameProbes Q x y u v := by
  obtain ⟨_,_,g,_⟩ := pair_value p x y
  obtain ⟨_,_,j,_⟩ := pair_value p u v
  obtain ⟨_,d,l,r⟩ := h
  obtain ⟨_,dt⟩ := d.total e
  have at' := (probe_at g d dt).mp l
  have bt := (probe_at j d dt).mp r
  have nt : ¬ Origin Q _ := fun bad => bad _ (p.symmetric at')
  exact (probe_equal p g j).mpr
    (p.axis_unique g.1 j.1 ((p.change (d.ray dt) nt _ _).mp (form_same p at' bt)))

theorem probe_cases (anc : Anchor Q e) (same : SameProbes Q x y u v) :
    CommonHit Q x y u v ∨ (Generation.Silent Q x y ∧ Generation.Silent Q u v) := by
  obtain ⟨a,ra,g,_⟩ := pair_value p x y
  rcases p.split ra with ha|na
  · have none : Generation.Silent Q x y := by
      intro D d hit
      obtain ⟨_,dt⟩ := d.total e
      exact ha _ ((probe_at g d dt).mp hit)
    exact .inr ⟨none,fun D d h => none D d ((same D d).mpr h)⟩
  · obtain ⟨_,ad⟩ := adjoint_exists p ra
    obtain ⟨_,_,_,m,mo,mt,_,ta,_⟩ := axial_contact p anc ad na
    obtain ⟨D,d,dt⟩ := p.moves.dilations _ (p.parallel_axis m mo (.inl rfl) mt)
    have hit := (probe_at g d dt).mpr (p.symmetric ta)
    exact .inl ⟨D,d,hit,(same D d).mp hit⟩

theorem rules_iff (anc : Anchor Q e) :
    PreservesProbes Q K ↔ HitRule Q K ∧ SilentRule Q K := by
  constructor
  · intro h
    exact ⟨fun _ _ _ _ common => h _ _ _ _ (common_probes p common),
      fun x y u v s t => h x y u v (fun D d =>
        ⟨fun g => (s D d g).elim,fun g => (t D d g).elim⟩)⟩
  · rintro ⟨hit,none⟩ x y u v same
    exact (probe_cases p anc same).elim (hit x y u v) (fun g => none x y u v g.1 g.2)

#print axioms probe_at
#print axioms probe_unit
#print axioms probe_equal
#print axioms probe_pair
#print axioms dual_probes
#print axioms common_probes
#print axioms probe_cases
#print axioms rules_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
