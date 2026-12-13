import NativeRoleProfile

/-! Labels may be reindexed by any total onto correspondence preserving
every occurrence. Only observed labels participate in a change of arguments. -/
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

variable {D M N : X → X → Prop}

def LabelMotion (K : X → X → X → Prop) (D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y}, D x y → CoLabel K x y

def ActiveLabel (K : X → X → X → Prop) (D : X → X → Prop) (x y : X) :=
  x=y ∨ LabelUse K x ∧ D x y

def RoleEdges (K : X → X → X → Prop) :=
  ∀ {x y}, Role K x y → SameRow (KernelEdges K) x y

def RoleAction (K : X → X → X → Prop) :=
  ∀ D, LabelMotion K D → Transport K (ActiveLabel K D)

def IndependentAction (K : X → X → X → Prop) :=
  ∀ D M N, LabelMotion K D → LabelMotion K M → LabelMotion K N →
    ∀ {x y z u v w}, ActiveLabel K D x u → ActiveLabel K M y v → N z w →
      (K x y z ↔ K u v w)

theorem all_label_motion (K : X → X → X → Prop) : LabelMotion K (CoLabel K) :=
  ⟨fun x => ⟨x,fun _ _ => Iff.rfl⟩,fun x => ⟨x,fun _ _ => Iff.rfl⟩,fun h => h⟩

theorem label_motion_iff : (∃ D, LabelMotion K D ∧ D x y) ↔ CoLabel K x y :=
  ⟨fun ⟨_,m,v⟩ => m.2.2 v,fun h => ⟨_,all_label_motion K,h⟩⟩

theorem LabelMotion.active (m : LabelMotion K D) (h : ActiveLabel K D x y) : Role K x y :=
  h.imp id fun a => ⟨a.1,m.2.2 a.2⟩

theorem active_label_iff : (∃ D, LabelMotion K D ∧ ActiveLabel K D x y) ↔ Role K x y :=
  ⟨fun ⟨_,m,v⟩ => m.active v,fun h => ⟨_,all_label_motion K,h⟩⟩

theorem role_transport_iff : RoleAction K ↔ Transport K (Role K) := by
  refine ⟨fun g => g _ (all_label_motion K),?_⟩
  intro h D m
  exact ⟨fun i => ⟨i,.inl rfl⟩,fun i => ⟨i,.inl rfl⟩,fun l r => h.2.2 (m.active l) (m.active r)⟩

theorem independent_action_iff : IndependentAction K ↔ RoleAction K := by
  constructor
  · intro h D m
    refine ⟨fun i => ⟨i,.inl rfl⟩,fun i => ⟨i,.inl rfl⟩,?_⟩
    intro x y u v xu yv z
    exact h D D _ m m (all_label_motion K) xu yv (fun _ _ => Iff.rfl)
  intro g D M N j k l x y z u v w xu yv zw
  have t := role_transport_iff.mp g
  exact (t.2.2 (j.active xu) (k.active yv) z).trans (l.2.2 zw u v)

theorem RoleAction.edges (g : RoleAction K) : RoleEdges K :=
  fun k _ => (role_transport_iff.mp g).bridge.edge k (.inl rfl)

theorem RoleAction.combined (g : RoleAction K) (t : Transport K S)
    (j : LabelMotion K D) (k : LabelMotion K M) (l : LabelMotion K N)
    (xu : S x u) (yv : S y v) (ua : ActiveLabel K D u a)
    (vb : ActiveLabel K M v b) (zw : N z w) : K x y z ↔ K a b w :=
  (t.2.2 xu yv z).trans ((independent_action_iff.mpr g) D M N j k l ua vb zw)

#print axioms LabelMotion
#print axioms ActiveLabel
#print axioms RoleEdges
#print axioms RoleAction
#print axioms IndependentAction
#print axioms all_label_motion
#print axioms label_motion_iff
#print axioms LabelMotion.active
#print axioms active_label_iff
#print axioms role_transport_iff
#print axioms independent_action_iff
#print axioms RoleAction.edges
#print axioms RoleAction.combined
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
