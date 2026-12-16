import ReturnMacBase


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
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}



/-- Cubic evaluation on nonnegative cuts is specified entirely by
    membership tests on the original nonnegative fixed scalars. -/
def mc_cubes (Q : X → X → Prop) (e f o : X) (U V : X → Prop) :=
  ∀ x a b, NormBelow Q e f o x → Times Q e f x x a → Times Q e f a x b → (U x ↔ V b)

theorem mc_root_data (s : Start Q e f o) (ox : NormBelow Q e f o x) :
    ∃ a b, Times Q e f x x a ∧ Times Q e f a x b := by
  have p := s.1.spine
  have fx := norm_square_fixed p (lub_cone s ox)
  obtain ⟨a,xx⟩ := p.product fx.1 fx.1
  obtain ⟨b,ax⟩ := p.product (product_axis xx) fx.1
  exact ⟨a,b,xx,ax⟩

theorem mc_root_nonneg (s : Start Q e f o) (ox : NormBelow Q e f o x)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b) : NormBelow Q e f o b := by
  have p := s.1.spine
  have sx := lub_cone s ox
  exact lub_nonneg s (square_product p (unit_central (cx_ab s))
    ⟨x,x,norm_square_fixed p sx,xx⟩ sx ax)

/-- Cubing reflects the order on nonnegative scalars. In the case
    y ≤ x, compare y³ with x²y, then cancel the nonzero x². -/
theorem mc_root_order (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormBelow Q e f o x) (oy : NormBelow Q e f o y)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b)
    (yy : Times Q e f y y u) (uy : Times Q e f u y v) :
    NormBelow Q e f b v ↔ NormBelow Q e f x y := by
  have p := s.1.spine
  have sx := lub_cone s ox
  have sy := lub_cone s oy
  have fx := norm_square_fixed p sx
  have fy := norm_square_fixed p sy
  refine ⟨?_,lim_cube_mono s sx sy xx ax yy uy⟩
  intro bv
  rcases lub_cases h s fy fx with yx|xy
  · have nx := lub_live s (norm_strict_right p s.from_contact oy yx)
    have sa : SquareValue Q e f a := ⟨x,x,fx,xx⟩
    have nc : NormsCentral Q e f := unit_central (cx_ab s)
    have ua := (Range.sq_order p s.from_contact (cx_ab s) sy sx yy xx).mpr (lub_le s yx)
    obtain ⟨_,ay⟩ := p.product (product_axis xx) fy.1
    exact (norm_mul_iff p nc sa (p.product_nonzero nx nx xx) ax ay).mp
      (norm_trans p s.from_contact bv (norm_mul p nc sy (cx_ab s uy) (cx_ab s ay) ua))
  exact xy

/-- If the cube of x overshoots t, there is a smaller argument whose
    cube still overshoots t. The midpoint also covers the case t=0. -/
theorem mc_root_reduce (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormBelow Q e f o x) (ot : NormBelow Q e f o t)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b) (tb : NormLess Q e t b) :
    ∃ w v z, NormBelow Q e f o w ∧ Times Q e f w w v ∧ Times Q e f v w z ∧
      NormLess Q e w x ∧ NormLess Q e t z := by
  have p := s.1.spine
  have ft := norm_square_fixed p (lub_cone s ot)
  have fb := norm_square_fixed p (lub_cone s (mc_root_nonneg s ox xx ax))
  have ob := norm_strict_right p s.from_contact ot tb
  have pos : NormLess Q e o x := by
    have oo := p.times_zero_right (zero_axis p.origin)
    have zero := norm_refl p (zero_axis p.origin)
    apply lub_lt s ox
    intro eq
    exact lub_absurd s ob ((mc_root_order h s ox zero xx ax oo oo).mpr (eq ▸ zero))
  obtain ⟨m,_,_,tm,mb,_⟩ := dy_middle s ft fb tb
  have om := norm_strict_right p s.from_contact ot tm
  obtain ⟨w,v,z,sw,ww,vw,lo,_,same⟩ := lim_cube_step h s pos om xx ax
  have fz := norm_square_fixed p (lub_cone s (mc_root_nonneg s (lub_nonneg s sw) ww vw))
  refine ⟨w,v,z,lub_nonneg s sw,ww,vw,?_,?_⟩
  · exact (lub_cases h s (norm_square_fixed p sw) (norm_square_fixed p (lub_cone s ox))).resolve_right
      (fun xw => lub_absurd s mb (lo.mpr xw))
  exact (lub_cases h s ft fz).resolve_right (fun zt => lub_absurd s mb
    (same.mpr (norm_trans p s.from_contact zt (lub_le s tm))))

#print axioms mc_cubes
#print axioms mc_root_data
#print axioms mc_root_nonneg
#print axioms mc_root_order
#print axioms mc_root_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
