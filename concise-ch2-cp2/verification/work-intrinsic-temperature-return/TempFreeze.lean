import TempApex


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release

open NativeIncidencePlane (Power)
variable {i j : Nat} {h k l : X}

/-- Pointwise loss of relative response in the cold limit. For each
    mark m, all represented temperatures T=b/(2a) with a ≥ nb and a
    positive have m*w<1. No real limits or cold endpoint are presumed. -/
def Vanishes (K : X → X → X → Prop) (e f x : X) :=
  ∀ m, Mark (Links K) e m → ∃ n : Nat, ∀ i j : Nat, 1 ≤ j → 1 ≤ i → n*j ≤ i →
    ∀ w, Response K e f x i j w → ∃ z, Times (Links K) e f m w z ∧ NormLess (Links K) e z e

theorem origin_retained (law : ReturnsAt K e f o) : ¬ Vanishes K e f o := by
  have p := (geometry law).1
  intro loss
  obtain ⟨n,small⟩ := loss e (depth_unit p)
  have le : 1 ≤ n*1+1 := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨z,mul,lt⟩ := small _ 1 Nat.le.refl le (Nat.le.step Nat.le.refl) e
    ((represented law).mpr (reference law _))
  exact lt.2 (p.incidence.rays.single mul (p.unit_right (product_axes mul).1))

theorem emitted (law : ReturnsAt K e f o) (out : K a a x) : Vanishes K e f x := by
  intro m mk
  obtain ⟨n,small⟩ := uniform_cold law mk
  exact ⟨n,fun i j hj _ le w resp => small i j hj le a x w out resp⟩

/-- The cold response cannot carry the diagonal of even a single
    surviving point. This applies to arbitrary histories, including
    infinite ones, and there is no new premise on the temperature path. -/
theorem forbidden (law : ReturnsAt K e f o) (x : X) :
    ∃ y, K x x y ∧ (∀ L, FullReply K L → L x x y) ∧ Vanishes K e f y ∧
      ∀ n : Nat, ∃ w, Response K e f y (n+2) 1 w ∧ ¬ Origin (Links K) w := by
  obtain ⟨y,_,out,_⟩ := Release.rises law x
  refine ⟨y,out,fun _ l => (MatchesAll.same (datum_full law.datum) l _ _ _).mp out,
    emitted law out,?_⟩
  intro n
  obtain ⟨w,wt,_,nw,_⟩ := weight law y (n+2)
  exact ⟨w,(represented law).mpr wt,nw⟩

theorem incompatible (law : ReturnsAt K e f o) :
    ¬ ∃ S : X → Prop, (∃ x, S x) ∧ (∀ x, S x → ¬ Vanishes K e f x) ∧
      ∀ x y, S x → (∀ L, FullReply K L → L x x y) → S y := by
  rintro ⟨S,⟨x,sx⟩,stay,step⟩
  obtain ⟨y,_,all,zero,_⟩ := forbidden law x
  exact stay y (step x y sx all) zero

theorem apex (law : ReturnsAt K e f o)
    (bound : ∀ t, SquareValue (Links K) e f t →
      ∃ m, Mark (Links K) e m ∧ NormBelow (Links K) e f t m) :
    (¬ Vanishes K e f x) ↔ Origin (Links K) x := by
  have p := (geometry law).1
  constructor
  · intro live
    obtain ⟨d,_,row,_⟩ := Release.rises law x
    rcases axis_split p (norm_square_fixed p (diagonal law row).1).1
      (show Radial (Links K) e e from .inl rfl) with eq|ne
    · exact (ball_compact_unit law row).mp eq
    apply False.elim
    apply live
    intro m mk
    obtain ⟨n,loss⟩ := off_axis law bound (fun ox => ne ((ball_compact_unit law row).mpr ox)) mk
    exact ⟨n,fun i j hj _ le => loss i j hj le⟩
  intro ox
  obtain rfl := p.pin ox
  exact origin_retained law

#print axioms Vanishes
#print axioms origin_retained
#print axioms emitted
#print axioms forbidden
#print axioms incompatible
#print axioms apex
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
