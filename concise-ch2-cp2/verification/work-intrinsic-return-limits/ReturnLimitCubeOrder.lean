import ReturnLimitBase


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

/-- Monotonicity of the cube on the cone of represented norms. -/
theorem lim_cube_mono (s : Start Q e f o) (sx : SquareValue Q e f x)
    (sy : SquareValue Q e f y) (xx : Times Q e f x x a) (ax : Times Q e f a x b)
    (yy : Times Q e f y y u) (uy : Times Q e f u y v) (xy : NormBelow Q e f x y) :
    NormBelow Q e f b v := by
  have p := s.1.spine
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  have sa : SquareValue Q e f a := ⟨x,x,norm_square_fixed p sx,xx⟩
  obtain ⟨_,ay⟩ := p.product (product_axis xx) (norm_square_fixed p sy).1
  have au := (Range.sq_order p s.from_contact (cx_ab s) sx sy xx yy).mpr xy
  exact norm_trans p s.from_contact (norm_mul p nc sa ax ay xy)
    (norm_mul p nc sy (cx_ab s ay) (cx_ab s uy) au)

/-- Cubing contracts below the unit and expands above the unit. -/
theorem lim_cube_unit (s : Start Q e f o) (sx : SquareValue Q e f x)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b) :
    (NormBelow Q e f x e → NormBelow Q e f b x) ∧
    (NormBelow Q e f e x → NormBelow Q e f x b) := by
  have p := s.1.spine
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  have ee := p.unit_right (show Radial Q e e from .inl rfl)
  have se : SquareValue Q e f e := ⟨e,e,adjoint_unit p,ee⟩
  have xe := p.unit_right (norm_square_fixed p sx).1
  exact ⟨fun l => norm_mul p nc sx (cx_ab s ax) xe
      ((Range.sq_order p s.from_contact (cx_ab s) sx se xx ee).mpr l),
    fun l => norm_mul p nc sx xe (cx_ab s ax)
      ((Range.sq_order p s.from_contact (cx_ab s) se sx ee xx).mpr l)⟩

/-- For positive x and t take r² = t/x and w² = xr. Then t = w²r.
    Comparing x³ with t is equivalent both to comparing x with w and
    to comparing w³ with t. The two square roots suffice to push any
    strict inequality toward equality without a continuity hypothesis. -/
theorem lim_cube_step (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormLess Q e o x) (ot : NormLess Q e o t)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b) :
    ∃ w v z, SquareValue Q e f w ∧ Times Q e f w w v ∧ Times Q e f v w z ∧
      (NormBelow Q e f b t ↔ NormBelow Q e f x w) ∧
      (NormBelow Q e f t b ↔ NormBelow Q e f w x) ∧
      (NormBelow Q e f b t ↔ NormBelow Q e f z t) := by
  have p := s.1.spine
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  have sx := lub_cone s (lub_le s ox)
  have st := lub_cone s (lub_le s ot)
  have nx := lub_live s ox
  have fx := norm_square_fixed p sx
  obtain ⟨u,_,xu,_⟩ := p.divide_left fx.1 nx (norm_square_fixed p st).1
  have su := square_remove p nc sx nx xu st
  obtain ⟨r,sr,rr⟩ := ge_root h s su
  obtain ⟨v,xr⟩ := p.product fx.1 (norm_square_fixed p sr).1
  have sv := square_product p nc sx sr xr
  obtain ⟨w,sw,ww⟩ := ge_root h s sv
  obtain ⟨z,vw⟩ := p.product (product_axis xr) (norm_square_fixed p sw).1
  have vr := p.associate xr rr xu
  obtain ⟨nv,nr⟩ := live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr vr)
    (lub_live s ot)
  have xr_le := (norm_mul_iff p nc sx nx (cx_ab s ax) xu).trans
    (Range.sq_order p s.from_contact (cx_ab s) sx sr xx rr)
  have rx_le := (norm_mul_iff p nc sx nx xu (cx_ab s ax)).trans
    (Range.sq_order p s.from_contact (cx_ab s) sr sx rr xx)
  refine ⟨w,v,z,sw,ww,vw,?_,?_,?_⟩
  · exact xr_le.trans ((norm_mul_iff p nc sx nx xx xr).symm.trans
      (Range.sq_order p s.from_contact (cx_ab s) sx sw xx ww))
  · exact rx_le.trans ((norm_mul_iff p nc sx nx xr xx).symm.trans
      (Range.sq_order p s.from_contact (cx_ab s) sw sx ww xx))
  have wr_le := (norm_mul_iff p nc sr nr (cx_ab s xr) rr).symm.trans
    (Range.sq_order p s.from_contact (cx_ab s) sw sr ww rr)
  exact xr_le.trans (wr_le.trans (norm_mul_iff p nc sv nv vw vr).symm)

#print axioms lim_cube_mono
#print axioms lim_cube_unit
#print axioms lim_cube_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
