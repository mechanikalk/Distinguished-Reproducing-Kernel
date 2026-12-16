import ReturnMacRecord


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

/-- Products of nonnegative members only. Including negative
    members of two lower sets would give spurious positive values. -/
def pm_raw (Q : X → X → Prop) (e f o : X) (U V : X → Prop) (z : X) :=
  ∃ x y, U x ∧ NormBelow Q e f o x ∧ V y ∧ NormBelow Q e f o y ∧ Times Q e f x y z

def pm_mul (Q : X → X → Prop) (e f o : X) (U V : X → Prop) :=
  mc_hull Q e f (pm_raw Q e f o U V)

/-- The cut has a strictly positive member. -/
def pm_live (Q : X → X → Prop) (e o : X) (U : X → Prop) :=
  ∃ x, U x ∧ NormLess Q e o x

theorem pm_nonneg (s : Start Q e f o) (ox : NormBelow Q e f o x)
    (oy : NormBelow Q e f o y) (xy : Times Q e f x y z) : NormBelow Q e f o z :=
  lub_nonneg s (square_product s.1.spine (unit_central (cx_ab s))
    (lub_cone s ox) (lub_cone s oy) xy)

theorem pm_mono (s : Start Q e f o) (ox : NormBelow Q e f o x)
    (oy : NormBelow Q e f o y) (xa : NormBelow Q e f x a) (yb : NormBelow Q e f y b)
    (xy : Times Q e f x y z) (ab : Times Q e f a b c) : NormBelow Q e f z c := by
  have p := s.1.spine
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  obtain ⟨_,ay⟩ := p.product (product_axes ab).1 (product_axes xy).2
  exact norm_trans p s.from_contact (norm_mul p nc (lub_cone s oy) (cx_ab s xy) (cx_ab s ay) xa)
    (norm_mul p nc (lub_cone s (norm_trans p s.from_contact ox xa)) ay ab yb)

variable {V W : X → Prop}

theorem pm_fixed (s : Start Q e f o) (z : X) (raw : pm_raw Q e f o U V z) :
    Adjoint Q e f z z := by
  obtain ⟨_,_,_,ox,_,oy,xy⟩ := raw
  exact mc_right s (adjoint_zero s.1.spine) (pm_nonneg s ox oy xy)

theorem pm_intro (s : Start Q e f o) (ux : U x) (ox : NormBelow Q e f o x)
    (vy : V y) (oy : NormBelow Q e f o y) (xy : Times Q e f x y z) :
    pm_mul Q e f o U V z := by
  have raw : pm_raw Q e f o U V z := ⟨x,y,ux,ox,vy,oy,xy⟩
  exact mc_in (pm_fixed s z raw) raw

theorem pm_bound (s : Start Q e f o) (ua : lub_upper Q e f U a) (vb : lub_upper Q e f V b)
    (ab : Times Q e f a b c) : lub_upper Q e f (pm_raw Q e f o U V) c := by
  refine ⟨ua.1.product s.1.spine vb.1 ab (cx_ab s ab),?_⟩
  rintro z ⟨x,y,ux,ox,vy,oy,xy⟩
  exact pm_mono s ox oy (ua.2 x ux) (vb.2 y vy) xy ab

theorem pm_pos (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    mc_pos Q e f o (pm_mul Q e f o U V) := by
  have p := s.1.spine
  have fo := adjoint_zero p
  have oo := norm_refl p fo.1
  have pop : pm_raw Q e f o U V o := ⟨o,o,u.2,oo,v.2,oo,p.times_zero_left fo.1⟩
  obtain ⟨a,ua⟩ := u.1.2.1
  obtain ⟨b,vb⟩ := v.1.2.1
  obtain ⟨c,ab⟩ := p.product ua.1.1 vb.1.1
  exact ⟨mc_close s (pm_fixed s) ⟨o,pop⟩ ⟨c,pm_bound s ua vb ab⟩,mc_in fo pop⟩

#print axioms pm_raw
#print axioms pm_mul
#print axioms pm_live
#print axioms pm_nonneg
#print axioms pm_mono
#print axioms pm_fixed
#print axioms pm_intro
#print axioms pm_bound
#print axioms pm_pos
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
