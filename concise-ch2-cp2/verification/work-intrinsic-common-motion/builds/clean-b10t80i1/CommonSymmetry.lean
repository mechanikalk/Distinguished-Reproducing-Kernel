import CommonRestriction
import CommonSwap

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

variable {P : Prop}

/- Full actions always pass to the restriction. The origin is
   recognized by the incidence, even if the labels move too. -/
theorem forward (r : ReturnsAt K e f o) (a : Agree L (Restrict K o P))
    (g : Corresponds D K K) : Corresponds D L L := by
  have d := ((graph_iff r).mp g).1
  have zero {x y} (m : D x y) : x=o ↔ y=o := by
    have p := r.spine
    exact ⟨fun q => p.pin ((d.origin m).mp (q.symm ▸ p.origin)),
      fun q => p.pin ((d.origin m).mpr (q.symm ▸ p.origin))⟩
  refine ⟨g.1,?_⟩
  intro x y z u v w dx dy dz
  exact (a x y z).trans ((and_congr (g.2 dx dy dz)
    (or_congr (and_congr (zero dx) (zero dy)) Iff.rfl)).trans (a u v w).symm)

/- When P fails, the transposition becomes a symmetry even though
   it breaks the original incidence. -/
theorem extra (r : ReturnsAt K e f o) (h : Focus K e o)
    (a : Agree L (Restrict K o P)) (n : ¬ P) :
    ∃ D, Corresponds D L L ∧ ¬ Corresponds D K K := by
  obtain ⟨D,c,m,_,z,u,_,bad⟩ := bad_swap r h
  have small (x y b) (v : L x y b) : x=o ∧ y=o ∧ b=e := by
    obtain ⟨k,p⟩ := (a x y b).mp v
    obtain ⟨rfl,rfl⟩ := p.resolve_right n
    exact ⟨rfl,rfl,single r k (r.1.1 _)⟩
  exact ⟨D,(tiny_symmetry small c m z u).2,bad⟩

theorem symmetries (r : ReturnsAt K e f o) (h : Focus K e o)
    (a : Agree L (Restrict K o P)) :
    (∀ D, Corresponds D L L ↔ Corresponds D K K) ↔ ¬ ¬ P := by
  constructor
  · intro same n
    obtain ⟨D,t,b⟩ := extra r h a n
    exact b ((same D).mp t)
  intro nn D
  refine ⟨fun m => ⟨m.1,?_⟩,forward r a⟩
  intro x y z u v w dx dy dz
  have send (p : P) : K x y z ↔ K u v w := by
    have eq := (Common.fixed_iff r a).mpr p
    exact (eq _ _ _).trans ((m.2 dx dy dz).trans (eq _ _ _).symm)
  exact ⟨fun v => stable_value r (fun no => nn (fun p => no ((send p).mp v))),
    fun v => stable_value r (fun no => nn (fun p => no ((send p).mpr v)))⟩

theorem shared_symmetries (r : ReturnsAt K e f o) (h : Focus K e o) :
    (∀ D, Corresponds D (Shared K e) (Shared K e) ↔ Corresponds D K K) ↔
    ¬ ¬ (∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z) :=
  symmetries r h (simultaneous r h)

theorem response_symmetries (r : ReturnsAt K e f o) (h : Focus K e o)
    (s : Script (Links K) e U) :
    (∀ D, Corresponds D (Redo K e U) (Redo K e U) ↔ Corresponds D K K) ↔
    ¬ ¬ (∃ z, Intersects (Links K) e U z) :=
  symmetries r h (response r h s)

/- Quantifying over arbitrary propositions is stronger than
   recovering the one specific proposition for a given script. -/
theorem logic_boundary (r : ReturnsAt K e f o) (h : Focus K e o) :
    (∀ P : Prop, (∀ D, Corresponds D (Restrict K o P) (Restrict K o P) ↔ Corresponds D K K) →
       Agree K (Restrict K o P)) ↔ BitCoverage K := by
  have eq (P : Prop) : Agree (Restrict K o P) (Restrict K o P) := fun _ _ _ => Iff.rfl
  apply Iff.trans _ r.source.coverage_iff.symm
  constructor
  · intro upgrade P
    have nn : ¬ ¬ (P ∨ ¬ P) := fun n => n (.inr (fun p => n (.inl p)))
    exact (Common.fixed_iff r (eq _)).mp (upgrade _ ((symmetries r h (eq _)).mpr nn))
  intro decide P same
  have nn := (symmetries r h (eq P)).mp same
  exact (Common.fixed_iff r (eq P)).mpr ((decide P).resolve_right nn)

#print axioms forward
#print axioms extra
#print axioms symmetries
#print axioms shared_symmetries
#print axioms response_symmetries
#print axioms logic_boundary

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
