import ReturnSubplaneComposition
import ReturnSubplaneDual
import ReturnSubplaneFrame
import ReturnSubplaneMeasure
import ReturnSubplaneLogic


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

/-- A copy on actual table names. Totality is required on the source.
    The final two clauses say that all outputs on image inputs lie in the image. -/
def gp_copy (Q : X → X → Prop) (e : X) (C D : Y → Y → Y → Prop)
    (E : Y) (T : X → Y → Prop) : Prop :=
  (∀ x, ∃ y, T x y) ∧ T e E ∧
  (∀ {x y i j}, T x i → T y j → (Q x y ↔ Links C i j)) ∧
  ir_carry T (Dual Q e true) C ∧ ir_carry T (Dual Q e false) D ∧
  ir_carry_ops T Q (Links C) e E ∧
  (∀ b, ir_carry T (Projective.quadrance Q e b) (Projective.quadrance (Links C) E b) ∧
    ir_carry T (Projective.spread Q e b) (Projective.spread (Links C) E b)) ∧
  ir_carry T (Projective.quadrance Q e true) (ReadQ C) ∧
  ir_carry T (Projective.spread Q e true) (ReadS C) ∧
  (∀ {x y i j}, T x i → T y j → ∀ w, C i j w ↔ ∃ z, Dual Q e true x y z ∧ T z w) ∧
  (∀ {x y i j}, T x i → T y j → ∀ w, D i j w ↔ ∃ z, Dual Q e false x y z ∧ T z w)

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

theorem gp_complete (s : Start Q e f o) (t : Start P i' j' o')
    (m : gp_axis Q e f P i' j' G) (sign : Bool)
    (d : ∀ y, ∃ z, H y z) (c : ir_carry H C (Dual P i' sign)) :
    let W := gp_through (gp_grid Q e f P i' j' G) H
    ∀ {x y i j}, W x i → W y j → ∀ w, C i j w ↔ ∃ z, Dual Q e sign x y z ∧ W z w := by
  intro W x y i j xi yj w
  obtain ⟨u,g,iu⟩ := xi
  obtain ⟨v,jy,jv⟩ := yj
  have ag : Agree (Dual Q e sign) (Dual Q e sign) := fun _ _ _ => Iff.rfl
  have bg : Agree (Dual P i' sign) (Dual P i' sign) := fun _ _ _ => Iff.rfl
  constructor
  · intro a
    obtain ⟨r,wr⟩ := d w
    obtain ⟨z,b,zr⟩ := (gp_labels s t m sign g jy ag bg r).mp ((c iu jv wr).mp a)
    exact ⟨z,b,r,gp_grid_axis s t m zr,wr⟩
  rintro ⟨z,b,l,zl,wl⟩
  exact (c iu jv wl).mpr ((gp_table s t m sign ag bg g jy zl).mp b)

theorem gp_present (s : Start Q e f o) (k : rf_solution R E C D')
    (v : cx_frame C E P i' j' o') (m : gp_axis Q e f P i' j' G) :
    ∃ H, Bridge (Links C) P H ∧ H E i' ∧
      gp_copy Q e C D' E (gp_through (gp_grid Q e f P i' j' G) H) := by
  obtain ⟨H,d,ee,b,c,ops,ms,rq,rs⟩ := gp_frame_readings k v
  have t := v.2.1
  let W := gp_grid Q e f P i' j' G
  have du (sign : Bool) : ir_carry W (Dual Q e sign) (Dual P i' sign) :=
    gp_table s t m sign (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  refine ⟨H,d,ee,gp_cover (gp_grid_total s t m) d.right,
    ⟨_,gp_grid_axis s t m (gp_one m),ee⟩,?_,
    gp_transfer (G:=W) (H:=H) (du true) @b,gp_transfer (G:=W) (H:=H) (du false) @c,
    gp_algebra (gp_logic s t m) ops,?_,
    gp_transfer (G:=W) (H:=H) (gp_quadrance s t m true) @rq,
    gp_transfer (G:=W) (H:=H) (gp_spread s t m true) @rs,
    gp_complete s t m true d.left @b,gp_complete s t m false d.left @c⟩
  · rintro _ _ _ _ ⟨_,a,i⟩ ⟨_,b,j⟩
    exact (gp_grid_edge s t m a b).trans (d.edge i j).symm
  intro sign
  obtain ⟨l,r⟩ := ms sign
  exact ⟨gp_transfer (G:=W) (H:=H) (gp_quadrance s t m sign) @l,
    gp_transfer (G:=W) (H:=H) (gp_spread s t m sign) @r⟩

#print axioms gp_copy
#print axioms gp_complete
#print axioms gp_present
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
