import NativeDirectionDual

/-! Compare two ordered pairs using the incidences after applying
the same dilation to the second argument of each pair. The tests
themselves require neither a chosen origin nor a marked direction. -/
set_option genInjectivity false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Pairing)
open PencilMoves (gram_axis)
variable {X : Type} {Q D : X → X → Prop} {K : X → X → X → Prop}
variable {e f i a b x y u v z t : X}

def ProbeHit (Q D : X → X → Prop) (x y : X) := ∃ t, D y t ∧ Q x t

def SameProbes (Q : X → X → Prop) (x y u v : X) :=
  ∀ D, Dilation Q D → (ProbeHit Q D x y ↔ ProbeHit Q D u v)

def CommonHit (Q : X → X → Prop) (x y u v : X) :=
  ∃ D, Dilation Q D ∧ ProbeHit Q D x y ∧ ProbeHit Q D u v

def Silent (Q : X → X → Prop) (x y : X) :=
  ∀ D, Dilation Q D → ¬ ProbeHit Q D x y

variable (p : ReciprocalPanel Q e f i)
include p

theorem probe_hit (g : Pairing Q e f x y a) (d : Dilation Q D) (dt : D e t) :
    ProbeHit Q D x y ↔ Q a t := by
  have test {w : X} (dw : D y w) : Q a t ↔ Q x w :=
    ((p.pairing_iff _ _ _).mpr g).2 t w
      ⟨d.ray dt,D,w,d,dt,dw,fun _ => Iff.rfl⟩
  refine ⟨fun ⟨_,dw,edge⟩ => (test dw).mpr edge,fun edge => ?_⟩
  obtain ⟨w,dw⟩ := d.total y
  exact ⟨w,dw,(test dw).mp edge⟩

theorem same_probes_iff (g : Pairing Q e f x y a) (h : Pairing Q e f u v b) :
    SameProbes Q x y u v ↔ a=b := by
  constructor
  · intro same
    obtain ⟨_,ho⟩ := p.incidence.origin
    apply p.incidence.unique ho (gram_axis g) (gram_axis h)
    intro t rt
    obtain ⟨D,d,dt⟩ := p.movements.dilations t rt
    exact (probe_hit p g d dt).symm.trans ((same D d).trans (probe_hit p h d dt))
  · rintro rfl D d
    obtain ⟨_,dt⟩ := d.total e
    exact (probe_hit p g d dt).trans (probe_hit p h d dt).symm

theorem common_hit_iff (g : Pairing Q e f x y a) (h : Pairing Q e f u v b) :
    CommonHit Q x y u v ↔ a=b ∧ ¬ Origin Q a := by
  constructor
  · rintro ⟨D,d,l,r⟩
    obtain ⟨t,dt⟩ := d.total e
    have left := (probe_hit p g d dt).mp l
    have right := (probe_hit p h d dt).mp r
    exact ⟨p.moves.radial_neighbor p.reflection p.incidence.rays (d.ray dt)
      (gram_axis g) (gram_axis h) ((p.symmetric _ _).mp left) ((p.symmetric _ _).mp right),
      fun o => o _ left⟩
  · rintro ⟨rfl,na⟩
    obtain ⟨_,rt,hit⟩ := p.moves.radial_hit p.reflection p.projection (gram_axis g) na
    obtain ⟨_,d,dt⟩ := p.movements.dilations _ rt
    exact ⟨_,d,(probe_hit p g d dt).mpr hit,(probe_hit p h d dt).mpr hit⟩

theorem silent_iff (g : Pairing Q e f x y a) : Silent Q x y ↔ Origin Q a := by
  constructor
  · intro none t hit
    obtain ⟨D,d,l,_⟩ := (common_hit_iff p g g).mpr ⟨rfl,fun o => o _ hit⟩
    exact none D d l
  · intro o D d hit
    obtain ⟨_,dt⟩ := d.total e
    exact o _ ((probe_hit p g d dt).mp hit)

theorem probes_cases (x y u v : X) :
    SameProbes Q x y u v ↔ CommonHit Q x y u v ∨ (Silent Q x y ∧ Silent Q u v) := by
  obtain ⟨_,g⟩ := p.moves.pairing_exists p.reflection p.projection x y
  obtain ⟨_,h⟩ := p.moves.pairing_exists p.reflection p.projection u v
  apply (same_probes_iff p g h).trans
  constructor
  · rintro rfl
    rcases p.moves.origin_split p.reflection (gram_axis g) with o|na
    · exact .inr ⟨(silent_iff p g).mpr o,(silent_iff p h).mpr o⟩
    · exact .inl ((common_hit_iff p g h).mpr ⟨rfl,na⟩)
  · rintro (hit|⟨l,r⟩)
    · exact ((common_hit_iff p g h).mp hit).1
    · exact p.moves.zero_unique ((silent_iff p g).mp l) ((silent_iff p h).mp r)

theorem probes_pairing (x y a : X) :
    Projective.pairing Q e x y a ↔ Radial Q e a ∧ SameProbes Q x y a e := by
  obtain ⟨_,ho⟩ := p.incidence.origin
  apply (p.pairing_iff _ _ _).trans
  constructor
  · intro g
    have r := gram_axis g
    exact ⟨r,(same_probes_iff p g (Direction.pair_first p (p.incidence.axis ho r))).mpr rfl⟩
  · rintro ⟨r,s⟩
    obtain ⟨_,g⟩ := p.moves.pairing_exists p.reflection p.projection x y
    exact (same_probes_iff p g (Direction.pair_first p (p.incidence.axis ho r))).mp s ▸ g

#print axioms probe_hit
#print axioms same_probes_iff
#print axioms common_hit_iff
#print axioms silent_iff
#print axioms probes_cases
#print axioms probes_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
