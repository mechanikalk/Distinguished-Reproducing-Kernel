import ReturnRigidEntry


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


variable {J : X → X → Prop} {S : X → Prop}

variable {M N : X → X → Prop}

/-- Exactly the three local tests with undirectedness removed. -/
def ge_direct_test (Q : X → X → Prop) (e o : X) :=
  rb_shift Q e o ∧ rb_local Q e o ∧
  ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧
    ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a

theorem ge_direct_bool :
    ∃ R : Bool → Bool → Prop, ge_direct_test R false false ∧
      R true false ∧ ¬ R false true := by
  let R := fun (_ y : Bool) => y=false
  have idTurn : rb_turn R Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ p y _ rfl
    obtain ⟨w,yw⟩ := p.1.1 y
    exact ⟨w,w,yw,yw,rfl⟩
  refine ⟨R,⟨rb_null_shift rfl,?_,?_⟩,rfl,fun eq => Bool.noConfusion eq⟩
  · intro a _ ra _
    exact .inl (ra.resolve_right (fun miss => miss ⟨false,rfl,rfl⟩)).symm
  intro x
  exact ⟨x,Eq,idTurn,rfl,⟨false,.inl rfl,fun _ => Iff.rfl⟩,false,false,rfl,.inl rfl,
    fun _ _ => Iff.rfl⟩

/-- J permutes columns within their radial directions. -/
def ge_direct_map (Q J : X → X → Prop) :=
  (∀ x, ∃ y, J x y) ∧ (∀ {x y}, J x y → J y x) ∧
    (∀ {x y z}, J x y → J x z → y=z) ∧
    (∀ {x y}, J x y → ∀ k, Radial Q k x ↔ Radial Q k y)

def ge_direct_twist (Q J : X → X → Prop) (x y : X) :=
  ∃ z, J y z ∧ Q x z

variable (p : ge_direct_map Q J)
include p

theorem ge_direct_read (yz : J y z) :
    ge_direct_twist Q J x y ↔ Q x z := by
  refine ⟨?_,fun v => ⟨z,yz,v⟩⟩
  rintro ⟨t,yt,h⟩
  exact p.2.2.1 yt yz ▸ h

theorem ge_direct_org : Origin (ge_direct_twist Q J) x ↔ Origin Q x := by
  constructor
  · intro h y xy
    obtain ⟨t,yt⟩ := p.1 y
    exact h t ⟨y,p.2.1 yt,xy⟩
  rintro h y ⟨z,_,xz⟩
  exact h z xz

theorem ge_direct_ray : Radial (ge_direct_twist Q J) x y ↔ Radial Q x y := by
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,xz,yz⟩
    obtain ⟨t,zt⟩ := p.1 z
    exact ⟨t,(ge_direct_read p zt).mp xz,(ge_direct_read p zt).mp yz⟩
  rintro ⟨t,xt,yt⟩
  obtain ⟨z,tz⟩ := p.1 t
  exact ⟨z,⟨t,p.2.1 tz,xt⟩,t,p.2.1 tz,yt⟩

theorem ge_direct_rows : SameRow (ge_direct_twist Q J) x y ↔ SameRow Q x y := by
  constructor
  · intro r z
    obtain ⟨t,zt⟩ := p.1 z
    exact (ge_direct_read p (p.2.1 zt)).symm.trans
      ((r t).trans (ge_direct_read p (p.2.1 zt)))
  intro r z
  obtain ⟨t,zt⟩ := p.1 z
  exact (ge_direct_read p zt).trans ((r t).trans (ge_direct_read p zt).symm)

theorem ge_direct_ali : Aligned (ge_direct_twist Q J) x y ↔ Aligned Q x y :=
  exists_congr fun _ => and_congr (ge_direct_ray p) (ge_direct_rows p)

theorem ge_direct_same : Same (ge_direct_twist Q J) k x y ↔ Same Q k x y := by
  constructor
  · intro r z rz
    obtain ⟨t,zt⟩ := p.1 z
    exact (ge_direct_read p (p.2.1 zt)).symm.trans
      ((r t ((ge_direct_ray p).mpr ((p.2.2.2 zt k).mp rz))).trans
        (ge_direct_read p (p.2.1 zt)))
  intro r z rz
  obtain ⟨t,zt⟩ := p.1 z
  exact (ge_direct_read p zt).trans
    ((r t ((p.2.2.2 zt k).mp ((ge_direct_ray p).mp rz))).trans (ge_direct_read p zt).symm)

theorem ge_direct_quiet : sx_quiet (ge_direct_twist Q J) k x ↔ sx_quiet Q k x := by
  constructor
  · intro r z rz xz
    obtain ⟨t,zt⟩ := p.1 z
    exact r t ((ge_direct_ray p).mpr ((p.2.2.2 zt k).mp rz)) ⟨z,p.2.1 zt,xz⟩
  rintro r z rz ⟨t,zt,xt⟩
  exact r t ((p.2.2.2 zt k).mp ((ge_direct_ray p).mp rz)) xt

omit p

#print axioms ge_direct_test
#print axioms ge_direct_bool
#print axioms ge_direct_map
#print axioms ge_direct_twist
#print axioms ge_direct_read
#print axioms ge_direct_org
#print axioms ge_direct_ray
#print axioms ge_direct_rows
#print axioms ge_direct_ali
#print axioms ge_direct_same
#print axioms ge_direct_quiet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
