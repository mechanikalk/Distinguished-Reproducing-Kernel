import ReturnScalarPhase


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

/-- Extend a relation on fixed scalars using one skew unit in each frame. -/
def cx_lift (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (E F I : Y)
    (T : X → Y → Prop) (x : X) (y : Y) :=
  ∃ a b c d, Cartesian Q e f i x a b ∧ Cartesian R E F I y c d ∧ T a c ∧ T b d

variable {x' y' z' a' b' c' d' u' v' : Y}

theorem cx_reflect (m : cx_lift Q e f i R E F I T x x') :
    cx_lift R E F I Q e f i (Reverse T) x' x := by
  obtain ⟨a,b,c,d,g,h,ac,bd⟩ := m
  exact ⟨c,d,a,b,h,g,ac,bd⟩

theorem cx_build (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) (rx : Radial Q e x) :
    ∃ y, cx_lift Q e f i R E F I T x y := by
  obtain ⟨a,b,g⟩ := cartesian_exists s.1.spine (cx_ab s) ph rx
  obtain ⟨c,ac⟩ := m.2.1 a g.realPart
  obtain ⟨d,bd⟩ := m.2.1 b g.imagPart
  obtain ⟨y,h,_⟩ := cartesian_point t.1.spine (cx_live t.1.spine pk).1 (m.1 ac).2 (m.1 bd).2
  exact ⟨y,a,b,c,d,g,h,ac,bd⟩

/-- The four intermediate products in the multiplication rule are
    self-adjoint. The transport needs no ambient multiplication map. -/
theorem cx_coeff (s : Start Q e f o) (m : cx_fixed Q e f R E F T)
    (ta : T a a') (tb : T b b') (tc : T c c') (td : T d d') (tu : T u u') (tv : T v v')
    (h : CartesianProduct Q e f a b c d u v) :
    CartesianProduct R E F a' b' c' d' u' v' := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have step {x y z : X} {r l : Y} (tx : T x r) (ty : T y l) (k : Times Q e f x y z) :
      ∃ w, T z w ∧ Times R E F r l w := by
    obtain ⟨w,zw⟩ := m.2.1 z ((m.1 tx).1.product p (m.1 ty).1 k (ab k))
    exact ⟨w,zw,(m.2.2.2.2 tx ty zw).mp k⟩
  obtain ⟨_,_,_,_,ac,bd,ad,bc,sub,sum⟩ := h
  obtain ⟨_,r,l⟩ := step ta tc ac
  obtain ⟨_,g,j⟩ := step tb td bd
  obtain ⟨_,a1,b1⟩ := step ta td ad
  obtain ⟨_,a2,b2⟩ := step tb tc bc
  exact ⟨_,_,_,_,l,j,b1,b2,(m.2.2.2.1 g tu r).mp sub,(m.2.2.2.1 a1 a2 tv).mp sum⟩

theorem cx_sum_lift (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    ir_carry (cx_lift Q e f i R E F I T) (Plus Q e f) (Plus R E F) := by
  rintro _ _ _ _ _ _ ⟨_,_,_,_,g,g',aa,bb⟩ ⟨_,_,_,_,h,h',cc,dd⟩ ⟨_,_,_,_,l,l',uu,vv⟩
  refine (cx_add s.1.spine (cx_ab s) ph g h l).trans (Iff.trans ?_
    (cx_add t.1.spine (cx_ab t) pk g' h' l').symm)
  exact and_congr (m.2.2.2.1 aa cc uu) (m.2.2.2.1 bb dd vv)

theorem cx_prod_lift (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    ir_carry (cx_lift Q e f i R E F I T) (Times Q e f) (Times R E F) := by
  rintro _ _ _ _ _ _ ⟨_,_,_,_,g,g',aa,bb⟩ ⟨_,_,_,_,h,h',cc,dd⟩ ⟨_,_,_,_,l,l',uu,vv⟩
  refine (cx_mul s.1.spine (cx_ab s) ph g h l).trans (Iff.trans ?_
    (cx_mul t.1.spine (cx_ab t) pk g' h' l').symm)
  exact ⟨cx_coeff s m aa bb cc dd uu vv,
    cx_coeff t (cx_reverse m) aa bb cc dd uu vv⟩

#print axioms cx_lift
#print axioms cx_reflect
#print axioms cx_build
#print axioms cx_coeff
#print axioms cx_sum_lift
#print axioms cx_prod_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
