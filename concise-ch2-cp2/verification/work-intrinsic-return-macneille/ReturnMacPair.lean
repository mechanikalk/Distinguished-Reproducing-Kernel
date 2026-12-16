import ReturnMacOutside
import ReturnMacRootTwin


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The same generated comparisons define the cube root of the
    doubled unit. The first plane has the cut only. The second
    plane has a point representing the cut. The two diagonal
    witnesses in the larger plane must both use new inputs. -/
theorem mc_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O b : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop)
      (G T : X → Y → Prop) (U : X → Prop) (V : Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      ge_exhaustive (Links K) e f o ∧ ¬ cb_target K e ∧ cb_target C E ∧
      gp_copy (Links K) e C D E G ∧ ¬ (∀ y, ∃ x, G x y) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧ G d b ∧
      (∃ y, C y y b) ∧ (∃ y, UnitInterior (Links C) y ∧ D y y b) ∧
      (∀ y, (C y y b ∨ D y y b) → ¬ ∃ x, G x y) ∧
      ge_match (Links K) e f o (Links C) E F O T ∧ T d b ∧
      mc_pos (Links K) e f o U ∧ mc_pos (Links C) E F O V ∧
      mc_cubes (Links K) e f o U (mc_point (Links K) e f d) ∧
      mc_cubes (Links C) E F O V (mc_point (Links C) E F b) ∧
      mc_twin T U V ∧ ¬ mc_real (Links K) e f U ∧ mc_real (Links C) E F V := by
  obtain ⟨X,K,L,e,f,o,S,p,miss,bd,ls,all⟩ := mc_first
  obtain ⟨Y,C,D,E,F,O,A,q,hit,bd',ls',root⟩ := mc_second
  have h := p.2.1
  have s := p.2.2.1
  have k := q.2.1
  have t := q.2.2.1
  obtain ⟨G,copy,proper⟩ := mc_proper h s all k t q.2.2.2.1 root
  have sp := s.1.spine
  have er := (adjoint_unit sp).1
  obtain ⟨d,two⟩ := (Seed.moves sp.incidence sp.moves).sum_exists sp.origin er er
  have m := ge_pair_match h s k t
  obtain ⟨b,db⟩ := m.2.1 d (cb_add cb_one cb_one two)
  have unit := (ge_match_unit s t m).1
  have two' := (m.2.2.2.1 unit unit db).mp two
  have l := p.2.2.2.2.1
  have r := q.2.2.2.2.1
  obtain ⟨i,c,g,out⟩ := mc_outside h s p.1 l miss k t q.1 r hit copy two two'
  obtain ⟨U,u,cu,ru⟩ := mc_two_root h s p.1 l two
  obtain ⟨V,v,cv,rv⟩ := mc_two_root k t q.1 r two'
  exact ⟨X,Y,K,L,C,D,e,f,o,d,E,F,O,b,S,A,G,_,U,V,hr_failure p bd ls,
    hr_failure q bd' ls',all,miss,hit,copy,proper,two,two',i,c,g,out,m,db,u,v,cu,cv,
    mc_root_twin h s t m u v cu cv (mc_twin_point h s t m db),
    fun real => miss (ru.mp real),rv.mpr hit⟩

#print axioms mc_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
