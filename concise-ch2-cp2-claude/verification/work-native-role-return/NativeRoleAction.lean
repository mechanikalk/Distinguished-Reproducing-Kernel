import NativeRoleActionLabels

/-! On the recovered incidence spine the action on rows is equivalent
to preservation of all incidence probes. For a table respecting probes
this also characterizes the independent action in every argument. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {D : X → X → Prop}

theorem RoleEdges.bridge (g : RoleEdges K) (p : Spine (KernelEdges K) e f o) :
    Bridge (KernelEdges K) (KernelEdges K) (Role K) := by
  refine ⟨fun i => ⟨i,.inl rfl⟩,fun i => ⟨i,.inl rfl⟩,?_⟩
  intro x y u v xu yv
  exact (g xu y).trans
    ⟨fun h => p.symmetric ((g yv u).mp (p.symmetric h)),
     fun h => p.symmetric ((g yv u).mpr (p.symmetric h))⟩

theorem role_bridge_iff (p : Spine (KernelEdges K) e f o) :
    Bridge (KernelEdges K) (KernelEdges K) (Role K) ↔ RoleEdges K :=
  ⟨fun t => fun r _ => t.edge r (.inl rfl),fun g => g.bridge p⟩

theorem role_probe_iff (p : Spine (KernelEdges K) e f o) :
    ProbeSymmetry (KernelEdges K) (Role K) ↔ RoleEdges K := by
  refine ⟨fun g => (role_bridge_iff p).mp (probe_bridge g),?_⟩
  intro g
  have d := g.bridge p
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv
  exact mirror_across p d xu yv (.inl rfl) (.inl rfl) (fun _ _ => Iff.rfl)

theorem RoleEdges.action (g : RoleEdges K) (p : Spine (KernelEdges K) e f o)
    (k : PreservesProbes (KernelEdges K) K) : RoleAction K := by
  have d := (role_probe_iff p).mpr g
  exact role_transport_iff.mpr ⟨d.1,d.2.1,fun l r => k _ _ _ _ (d.2.2 l r)⟩

theorem role_action_iff (p : Spine (KernelEdges K) e f o) (k : PreservesProbes (KernelEdges K) K) :
    RoleAction K ↔ RoleEdges K :=
  ⟨RoleAction.edges,fun g => g.action p k⟩

theorem independent_edges_iff (p : Spine (KernelEdges K) e f o)
    (k : PreservesProbes (KernelEdges K) K) : IndependentAction K ↔ RoleEdges K :=
  independent_action_iff.trans (role_action_iff p k)

theorem LabelMotion.fixed (m : LabelMotion K D) (d : Datum K e f o) (u : LabelUse K x)
    (v : D x y) : x=y :=
  (m.active (.inr ⟨u,v⟩)).unique (datum_functional d)

theorem datum_active (d : Datum K e f o) (m : LabelMotion K D) :
    ActiveLabel K D x y ↔ x=y :=
  ⟨fun h => (m.active h).unique (datum_functional d),fun h => .inl h⟩

theorem datum_action (d : Datum K e f o) : RoleAction K := by
  intro D m
  refine ⟨fun i => ⟨i,.inl rfl⟩,fun i => ⟨i,.inl rfl⟩,?_⟩
  intro x y u v xu yv z
  obtain rfl := (datum_active d m).mp xu
  obtain rfl := (datum_active d m).mp yv
  exact Iff.rfl

theorem datum_independent (d : Datum K e f o) : IndependentAction K :=
  independent_action_iff.mpr (datum_action d)

#print axioms RoleEdges.bridge
#print axioms role_bridge_iff
#print axioms role_probe_iff
#print axioms RoleEdges.action
#print axioms role_action_iff
#print axioms independent_edges_iff
#print axioms LabelMotion.fixed
#print axioms datum_active
#print axioms datum_action
#print axioms datum_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
