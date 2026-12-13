import NativeGenerationProbesCore

/-! Two tests on label fibres replace projection. Each test is stated
in terms of incidence and the table only. Totality on the calibration
line then suffices for totality everywhere. -/
set_option genInjectivity false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Pairing)
open PencilMoves (gram_axis)
variable {X : Type} {Q D : X → X → Prop} {K : X → X → X → Prop}
variable {e f i a b x y u v z t : X}

def HitRule (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∀ x y u v, CommonHit Q x y u v → ∀ z, K x y z ↔ K u v z

def SilentRule (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∀ x y u v, Silent Q x y → Silent Q u v → ∀ z, K x y z ↔ K u v z

def PreservesProbes (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∀ x y u v, SameProbes Q x y u v → ∀ z, K x y z ↔ K u v z

def LineTotal (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ a, Radial Q e a → ∃ z, K a e z

def LineSingle (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ a, Radial Q e a → ∀ z t, K a e z → K a e t → z=t

variable (p : ReciprocalPanel Q e f i)
include p

theorem rules_iff : PreservesProbes Q K ↔ HitRule Q K ∧ SilentRule Q K := by
  constructor
  · intro same
    exact ⟨fun x y u v h => same x y u v ((probes_cases p _ _ _ _).mpr (.inl h)),
      fun x y u v l r => same x y u v ((probes_cases p _ _ _ _).mpr (.inr ⟨l,r⟩))⟩
  · rintro ⟨hit,none⟩ x y u v h
    exact ((probes_cases p x y u v).mp h).elim (hit x y u v)
      (fun g => none x y u v g.1 g.2)

theorem projects_of_probes (h : PreservesProbes Q K) : Projects Q e K := by
  intro x y z entry
  obtain ⟨a,g⟩ := p.moves.pairing_exists p.reflection p.projection x y
  have value := (p.pairing_iff _ _ _).mpr g
  exact ⟨a,value,(h x y a e ((probes_pairing p x y a).mp value).2 z).mp entry⟩

theorem total_of_probes (h : PreservesProbes Q K) (line : LineTotal Q e K) :
    ∀ x y, ∃ z, K x y z := by
  intro x y
  obtain ⟨a,g⟩ := p.moves.pairing_exists p.reflection p.projection x y
  obtain ⟨z,entry⟩ := line a (gram_axis g)
  have value := (p.pairing_iff _ _ _).mpr g
  exact ⟨z,(h x y a e ((probes_pairing p x y a).mp value).2 z).mpr entry⟩

theorem projects_iff (tot : ∀ x y, ∃ z, K x y z) (one : LineSingle Q e K) :
    Projects Q e K ↔ PreservesProbes Q K := by
  refine ⟨fun g => ?_,projects_of_probes p⟩
  have unique {x y u v z t : X} (same : SameProbes Q x y u v)
      (k : K x y z) (l : K u v t) : z=t := by
    obtain ⟨a,r,c⟩ := g _ _ _ k
    obtain ⟨_,s,d⟩ := g _ _ _ l
    obtain rfl := (same_probes_iff p ((p.pairing_iff _ _ _).mp r)
      ((p.pairing_iff _ _ _).mp s)).mp same
    exact one _ r.1 _ _ c d
  intro x y u v same z
  obtain ⟨_,left⟩ := tot x y
  obtain ⟨_,right⟩ := tot u v
  exact ⟨fun k => (unique same k right).symm ▸ right,
    fun l => unique same left l ▸ left⟩

theorem projects_iff_rules (tot : ∀ x y, ∃ z, K x y z) (one : LineSingle Q e K) :
    Projects Q e K ↔ HitRule Q K ∧ SilentRule Q K :=
  (projects_iff p tot one).trans (rules_iff p)

theorem scale_single {s : Bool} (test : ScaleTest Q e K s) : LineSingle Q e K := by
  intro a ra z t k l
  obtain ⟨_,_,_,one⟩ := p.dual_value s a e
  exact (one _ (test _ _ ra k)).trans (one _ (test _ _ ra l)).symm

theorem calibrate_probes (s : Bool) :
    Agree K (Dual Q e s) ↔ HitRule Q K ∧ SilentRule Q K ∧ LineTotal Q e K ∧ ScaleTest Q e K s := by
  apply (Direction.calibrate p s).trans
  constructor
  · rintro ⟨tot,g,test⟩
    obtain ⟨hit,none⟩ := (projects_iff_rules p tot (scale_single p test)).mp g
    exact ⟨hit,none,fun a _ => tot a e,test⟩
  · rintro ⟨hit,none,line,test⟩
    have h := (rules_iff p).mpr ⟨hit,none⟩
    exact ⟨total_of_probes p h line,projects_of_probes p h,test⟩

omit p in
theorem raw_iff_probes : Raw K ↔
    HitRule (TableEdges K) K ∧ SilentRule (TableEdges K) K ∧
    ∃ e f, let Q := TableEdges K
      PlaneData Q e f ∧ LineTotal Q e K ∧ ∃ b, ScaleTest Q e K b := by
  constructor
  · rintro ⟨tot,e,f,d,g,b,test⟩
    obtain ⟨_,m⟩ := Direction.plane_iff.mp d
    obtain ⟨hit,none⟩ := (projects_iff_rules m.panel tot (scale_single m.panel test)).mp g
    exact ⟨hit,none,e,f,d,fun a _ => tot a e,b,test⟩
  · rintro ⟨hit,none,e,f,d,line,b,test⟩
    obtain ⟨_,m⟩ := Direction.plane_iff.mp d
    have h := (rules_iff m.panel).mpr ⟨hit,none⟩
    exact ⟨total_of_probes m.panel h line,e,f,d,projects_of_probes m.panel h,b,test⟩

#print axioms HitRule
#print axioms SilentRule
#print axioms PreservesProbes
#print axioms rules_iff
#print axioms projects_of_probes
#print axioms total_of_probes
#print axioms projects_iff
#print axioms projects_iff_rules
#print axioms scale_single
#print axioms calibrate_probes
#print axioms raw_iff_probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
