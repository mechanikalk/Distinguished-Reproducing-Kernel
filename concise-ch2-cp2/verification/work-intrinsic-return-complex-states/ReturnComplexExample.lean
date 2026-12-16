import ReturnComplexFrame
import ReturnComplexObject

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- A single object can carry a genuine open ball and an unbounded
    unit scale and still omit completed points. The value two on the
    reverse face separates the two earlier examples even in this form. -/
theorem cs_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f o d i : X) (E F O b : Y),
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Start (Links K) e f o ∧ rf_law (Links K) e o ∧ AxialPhase (Links K) e f o i ∧
      hr_unbounded (Links K) e f ∧
      ¬ (∀ α β, cs_state (Links K) e f α → cs_state (Links K) e f β →
        ∃ x, cs_grid (Links K) e f i x α β) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b ∧
      Start (Links C) E F O := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,d,E,F,O,b,_,_,_,p,q,_,_,dd,bb,no,yes,w,_⟩ := sd_pair
  obtain ⟨_,h,s,r,_,⟨i,ph⟩,_⟩ := p.1
  obtain ⟨_,_,t,v,_⟩ := q.1
  have kl := (cs_face_independent r).1
  have cd := (cs_face_independent v).1
  refine ⟨X,Y,K,C,e,f,o,d,i,E,F,O,b,
    cs_face_replace r (fun _ _ _ => Iff.rfl) kl,
    cs_face_replace v (fun _ _ _ => Iff.rfl) cd,s,h,ph,
    (hr_single_iff h s).mp p.2.2.2.1,
    fun all => w.1 ((cs_eval_joint h s ph).mp ((cs_grid_onto s).mp all)).1,
    dd,bb,?_,?_,t⟩
  · rintro ⟨x,y,ix,iy,k⟩
    exact no ⟨x,y,ix,iy,(kl _ _ _).mp k⟩
  obtain ⟨x,y,ix,iy,k⟩ := bs_weaken yes
  exact ⟨x,y,ix,iy,(cd _ _ _).mpr k⟩

#print axioms cs_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
