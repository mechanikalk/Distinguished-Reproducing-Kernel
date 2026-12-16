import ReturnTriangleJoint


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

/-- A common measurement on one side and just one matching output
    on the other suffice to test orthogonality. Either order is allowed. -/
theorem tg_mixed (h : rf_law Q e o) (obs : rf_observe Q e K L)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v)
    (xy : Projective.pairing Q e x y o)
    (a : tg_side Q e true x y u v ∨ nx_echo K x y u v)
    (b : tg_side Q e false x y u v ∨ nx_echo L x y u v) :
    Projective.pairing Q e u v o := by
  obtain ⟨_,s⟩ := ev_forward (rf_forward h).1
  have p := s.1.spine
  obtain ⟨k,t⟩ := (rf_seen (rf_forward h).1).mp obs
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,_,uv,_⟩ := pair_value p u v
  obtain ⟨_,_,vu,_⟩ := pair_value p v u
  have zero := adjoint_unique p (pair_hermitian p xy yx) (adjoint_zero p)
  obtain ⟨_,_,_,_,_,fa,fb,fc,fd,pp,qq⟩ :=
    a.elim (tg_product s true l r) (nx_forms p s.from_contact (cx_ab s) true k)
  obtain ⟨_,_,_,_,_,ga,gb,gc,gd,mm,nn⟩ :=
    b.elim (tg_product s false l r) (nx_forms p s.from_contact (cx_ab s) false t)
  have g := nx_resolve p (cx_ab s) pp mm qq nn (nx_plus p xy fa) (nx_plus p yx fb)
    (nx_minus p xy ga) (nx_minus p yx gb) (nx_plus p uv fc) (nx_plus p vu fd)
    (nx_minus p uv gc) (nx_minus p vu gd)
  rcases g with q|q
  · exact q.1.symm ▸ uv
  exact (q.2.symm.trans zero) ▸ uv

#print axioms tg_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
