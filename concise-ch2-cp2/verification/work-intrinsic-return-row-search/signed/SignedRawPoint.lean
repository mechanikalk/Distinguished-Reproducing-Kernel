import SignedRawMirror
import SignedRawRead
import SignedLiteralPoints

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Supply the original point-only clause for the given table. Keep
    the diagonal reading and its opposite fixed across the entire
    column, including every alternative name of each old output. -/
theorem hs_raw_point (s : rax_solution (Links K) e K L) : hs_point_return K := by
  obtain ⟨o,f,M,D,P,w,first,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨y,ee,_⟩ := (ac_total w e e).1
  obtain ⟨j,yj,_⟩ := g.inverse y
  have mirror := (hs_raw_mirror w (hs_raw_factor w ee).1).mpr yj
  have unit := (first o o e).mpr (ac_unit w (ap_zero w o)).1
  refine ⟨o,e,y,j,g.origin,unit,(first e e y).mpr ee,mirror,?_⟩
  intro a x ae
  obtain ⟨d,u,v,_,du,dv,xy,uv⟩ := hs_raw_close w ((first a e x).mp ae) ee
  obtain ⟨k,vk,_⟩ := g.inverse v
  have opposite := (hs_raw_mirror w (hs_raw_factor w dv).1).mpr vk
  obtain ⟨r,xr,ur⟩ := hs_raw_common w xy uv
  obtain ⟨_,xj,uk⟩ := hs_raw_scale w xy uv ((an_left w en).mpr yj) ((an_left w en).mpr vk)
  obtain ⟨t,xt,ut⟩ := hs_raw_common w xj uk
  exact ⟨d,u,v,k,r,t,(first d e u).mpr du,(first e d v).mpr dv,opposite,
    (first x y r).mpr xr,(first u v r).mpr ur,(first x j t).mpr xt,(first u k t).mpr ut⟩

#print axioms hs_raw_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
