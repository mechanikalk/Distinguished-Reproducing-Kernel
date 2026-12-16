import ReturnUniformRigid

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


variable {P R U V A B T : X → X → Prop}

/-- The axis target of a centred parallel motion determines every row,
    including rows off the axis. -/
theorem uf_rigid_unit (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q R) (po : P o o) (ro : R o o)
    (ea : P e a) (eb : R e b) (ab : SameRow Q a b)
    (xu : P x u) (xv : R x v) : SameRow Q u v := by
  have sep : ¬ SameRow Q o e := fun s => ex_live_e g.1 g.2.1
    (fun t h => (gr_origin g).1 t ((s t).mpr h))
  exact uf_rigid g p r sep po ro (fun _ => Iff.rfl) ea eb ab xu xv

/-- Every centred parallel motion is already the first component of a
    paired motion. No action on columns is supplied. -/
theorem uf_rigid_pair (g : gr_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) : ∃ V, sc_pair Q P V := by
  have live := ex_live_e g.1 g.2.1
  have z := (gr_origin g).1
  obtain ⟨a,ea⟩ := p.total e
  have ra := ge_aligned live (fun h => live (h.symm ▸ z)) g.2.2.1 (uf_aligned g p oo ea)
  obtain ⟨⟨U,V,d,ua⟩,_⟩ := (ge_target live g.2.2.1 ra).resolve_left
    (fun h => live ((uf_live g p oo ea).mpr (h.symm ▸ z)))
  obtain ⟨r,ro⟩ := uf_pair g d
  have cmp {x y t} (xy : P x y) (xt : U x t) : SameRow Q y t :=
    uf_rigid_unit g p r oo ro ea ua (fun _ => Iff.rfl) xy xt
  refine ⟨V,⟨p.total,p.onto,?_⟩,d.2.1,?_⟩
  · intro x y xy k
    obtain ⟨t,xt⟩ := d.1.1 x
    exact (d.1.2.2 xt k).trans (fc_aligned (cmp xy xt)).symm
  intro x y u v xu yv
  obtain ⟨t,xt⟩ := d.1.1 x
  exact (d.2.2 xt yv).trans (cmp xu xt v).symm

theorem uf_rigid_pair_iff (g : gr_base Q e o M) :
    (∃ V, sc_pair Q P V) ↔ Generation.Parallel Q P ∧ P o o :=
  ⟨fun ⟨_,d⟩ => uf_pair g d,fun h => uf_rigid_pair g h.1 h.2⟩

/-- All the possible second components give the same action on rows. -/
theorem uf_rigid_partner (g : gr_base Q e o M) (d : sc_pair Q P U) (k : sc_pair Q P V)
    (xu : U x u) (xv : V x v) : SameRow Q u v := by
  intro t
  obtain ⟨y,yt⟩ := d.1.2.1 t
  exact ((sc_swap g.1 d).2.2 xu yt).symm.trans ((sc_swap g.1 k).2.2 xv yt)

#print axioms uf_rigid_unit
#print axioms uf_rigid_pair
#print axioms uf_rigid_pair_iff
#print axioms uf_rigid_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
