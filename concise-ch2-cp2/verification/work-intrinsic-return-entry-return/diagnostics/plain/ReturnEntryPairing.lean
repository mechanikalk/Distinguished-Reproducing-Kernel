import ReturnEntryChart
import ReturnEntryPlus
import ReturnEntryPolarity

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- In the normalized incidence the measurement on actual labels
agrees pointwise with the projective pairing in reverse order. -/
theorem ent_pairing (g : uc_base Q e o M) :
    ent_kernel Q e x y t ↔ Projective.pairing Q e y x t := by
  have base := (cpx_marked.mpr (oc_backward (cf_plain g))).1
  obtain ⟨Y,R,F,E,I,O,d,sep,distinct,de,_,p,_⟩ := uc_plane g
  obtain ⟨a,dx⟩ := d.left x
  obtain ⟨b,dy⟩ := d.left y
  obtain ⟨c,rc,bc,only⟩ := pair_value p b a
  obtain ⟨z,dz,_,rz⟩ := d.flip.ray de rc
  have read : ent_kernel Q e x y z := by
    refine ⟨rz,?_⟩
    intro H J test
    have m := (cpx_pairs base).1 H J test
    have pair := ir_pair d m
    obtain ⟨i,hi⟩ := m.1.1 e
    obtain ⟨j,hj⟩ := m.1.1 x
    obtain ⟨i',di⟩ := d.left i
    obtain ⟨j',dj⟩ := d.left j
    have ei : ir_push F H E i' := ⟨_,_,de,di,hi⟩
    have aj : ir_push F H a j' := ⟨_,_,dx,dj,hj⟩
    obtain ⟨r,ir⟩ := adjoint_exists p ((p.aligned_axis i').mp (pair.1.aligned ei))
    obtain ⟨v,cr⟩ := p.product rc ir.1
    have left := pair_right p (sc_parallel p pair) (sc_fixed p pair) ei ir aj bc cr
    have right := pair_right p (sc_parallel p pair) (sc_fixed p pair) ei ir ei (p.unit_pair rc) cr
    have eq := (pair_hit p left).trans (pair_hit p right).symm
    have same := (d.edge dy dj).trans (eq.trans (d.edge dz di).symm)
    exact (ent_row m hj).trans ((Iff.intro (g.1 j y) (g.1 y j)).trans
      (same.trans ((Iff.intro (g.1 z i) (g.1 i z)).trans (ent_row m hi).symm)))
  obtain ⟨t',dt⟩ := d.left t
  have l : DistinctAxis R E := fun _ h => sep _ _ h
  have carry := ir_carry_pairing distinct l d de dy dx dt
  constructor
  · intro k
    obtain rfl := ent_unique base read k
    exact carry.mpr (sep _ _ (d.same_row dz dt) ▸ bc)
  intro target
  obtain rfl := only t' (carry.mp target)
  exact ent_row_pin base rz ((ir_push_row d dz dt).mpr (fun _ => Iff.rfl)) ▸ read

#print axioms ent_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
