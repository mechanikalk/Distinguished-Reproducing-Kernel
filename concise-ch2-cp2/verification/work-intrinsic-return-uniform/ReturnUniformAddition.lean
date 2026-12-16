import ReturnUniformFour
import ReturnUniformSquare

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

/-- The entire additive group on incidence rows is already present
    before ruling out a fixed point. It is independent of the polarity sign. -/
theorem uf_addition (g : gr_base Q e o M) : SumLaws Q o := by
  have slides := uf_slides g
  have four := uf_four g
  have zero := (gr_origin g).1
  have ho : ∃ v, Origin Q v := ⟨o,zero⟩
  have rev := Generation.intrinsic_reversible ho slides four
  have pin {z : X} (s : SameRow Q o z) : z = o :=
    (uf_classify g _).1.mp (fun k h => zero k ((s k).mpr h))
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,w⟩ := rev.total y x
    have eq := pin (four_comm four zero rev.toProbeSum v w)
    exact ⟨y,v,eq ▸ w⟩
  have at_origin {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : T x y o := by
    obtain ⟨z,w⟩ := t.total x y
    exact pin (Generation.intrinsic_single ho four v ⟨_,t,w⟩) ▸ w
  refine ⟨zero,slides,four,rev,fun s t => Generation.intrinsic_single ho four s t,
    fun a b u v => four_assoc four zero rev.toProbeSum a b u v,
    fun s t => four_comm four zero rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho four h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun w _ => eq w) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (g.1 _ _ h))).mp h,
      fun h => (back (fun o => o z (g.1 _ _ h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide four zero u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨at_origin t u,at_origin t v⟩⟩

theorem uf_pull (g : gr_base Q e o N) (m : Generation.Parallel Q M) (fix : M o o)
    (xa : M x a) (yb : M y b) (zc : M z c) (s : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z := by
  obtain ⟨T,h,t⟩ := s
  let R := fun u v w => ∃ j k l, M u j ∧ M v k ∧ M w l ∧ T j k l
  refine ⟨R,⟨?_,?_,?_⟩,a,b,c,xa,yb,zc,t⟩
  · intro u v
    obtain ⟨j,mj⟩ := m.total u
    obtain ⟨k,mk⟩ := m.total v
    obtain ⟨l,out⟩ := h.total j k
    obtain ⟨_,ml⟩ := m.onto l
    exact ⟨_,j,k,l,mj,mk,ml,out⟩
  · intro u hu v
    obtain rfl := (uf_classify g _).1.mp hu
    obtain ⟨j,mj⟩ := m.total v
    exact ⟨⟨_,j,j,fix,mj,mj,(h.zero hu j).1⟩,⟨j,_,j,mj,fix,mj,(h.zero hu j).2⟩⟩
  · rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,w,g⟩ ⟨_,_,_,u',v',w',g'⟩
    exact (m.compare nk w w').mpr
      (h.compatible nk ((m.compare nk u u').mp dx) ((m.compare nk v v').mp dy) g g')

theorem uf_linear (g : gr_base Q e o M) (d : sc_pair Q U V)
    (xa : U x a) (yb : U y b) (zc : U z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c :=
  uf_pull g (parallel_reverse (uf_pair g d).1) (uf_pair g d).2 xa yb zc s

#print axioms uf_addition
#print axioms uf_pull
#print axioms uf_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
