import ReturnProdUnique
import ReturnProdMatch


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

/-- The same two comparison radii for the doubled unit. Only the
    larger plane represents either radius by an original scalar. -/
theorem pm_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O b : Y) (S : Nat → X → Prop) (S' : Nat → Y → Prop)
      (G T : X → Y → Prop) (U W A B : X → Prop) (U' W' A' B' : Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O S' ∧
      gp_copy (Links K) e C D E G ∧ ¬ (∀ y, ∃ x, G x y) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧ G d b ∧
      ge_match (Links K) e f o (Links C) E F O T ∧ T d b ∧
      pm_channels (Links K) e f o (mc_point (Links K) e f d) U W A B ∧
      pm_channels (Links C) E F O (mc_point (Links C) E F b) U' W' A' B' ∧
      mc_twin T U U' ∧ mc_twin T W W' ∧ mc_twin T A A' ∧ mc_twin T B B' ∧
      ¬ mc_real (Links K) e f A ∧ ¬ mc_real (Links K) e f B ∧
      mc_real (Links C) E F A' ∧ mc_real (Links C) E F B' ∧
      ¬ (∃ x, K x x d) ∧ ¬ (∃ x, UnitInterior (Links K) x ∧ L x x d) ∧
      (∃ y, C y y b) ∧ (∃ y, UnitInterior (Links C) y ∧ D y y b) ∧
      (∀ y, (C y y b ∨ D y y b) → ¬ ∃ x, G x y) := by
  obtain ⟨X,Y,K,L,C,D,e,f,o,d,E,F,O,b,S,S',G,T,_,_,p,q,_,miss,_,copy,proper,
    two,two',db,c,g,out,m,matchD,_⟩ := mc_pair
  have h := p.1.2.1
  have s := p.1.2.2.1
  have k := q.1.2.1
  have t := q.1.2.2.1
  have bd := (hr_fixed_iff h s p.1.1).mp p.2.1
  have bd' := (hr_fixed_iff k t q.1.1).mp q.2.1
  have obs := p.1.2.2.2.2.1
  obtain ⟨U,W,A,B,l,la,lb⟩ := pm_native h s p.1.1 obs bd (lub_le s (hr_raise s two))
  obtain ⟨U',W',A',B',r,ra,rb⟩ := pm_native k t q.1.1 q.1.2.2.2.2.1 bd'
    (lub_le t (hr_raise t two'))
  obtain ⟨u,w,a,b'⟩ := pm_match h s bd k t bd' m l r (mc_twin_point h s t m matchD)
  have test := mc_two h s p.1.1 obs two
  have noA := fun hit => miss (test.1.mpr hit)
  have noB := fun hit => miss (test.2.1.mpr hit)
  exact ⟨X,Y,K,L,C,D,e,f,o,d,E,F,O,b,S,S',G,T,U,W,A,B,U',W',A',B',p,q,copy,proper,
    two,two',db,m,matchD,l,r,u,w,a,b',fun real => noA (la.mp real),
    fun real => noB (lb.mp real),ra.mpr c,rb.mpr g,noA,noB,c,g,out⟩

#print axioms pm_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
