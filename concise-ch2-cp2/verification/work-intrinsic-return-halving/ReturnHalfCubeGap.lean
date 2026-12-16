import ReturnHalfDistance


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

/-- Move the three factors from x to y one at a time. The increments
    are d times x², xy and y². Each multiplier lies below the unit. -/
theorem hr_cube_gap (s : Start Q e f o) (ix : dy_in Q e o e x) (iy : dy_in Q e o e y)
    (xy : NormLess Q e x y) (xd : Plus Q e f x d y)
    (xx : Times Q e f x x u) (ux : Times Q e f u x a)
    (yy : Times Q e f y y v) (vy : Times Q e f v y b)
    (dd : Plus Q e f d d z) (zd : Plus Q e f z d t)
    (ar : Plus Q e f a r b) : NormBelow Q e f r t := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have ab : Abelian Q e f := cx_ab s
  have nc : NormsCentral Q e f := unit_central ab
  have sx := lub_cone s ((norm_test p s.from_contact _ _).mp ix.1)
  have sy := lub_cone s ((norm_test p s.from_contact _ _).mp iy.1)
  have sd := lub_cone s (lub_le s (hr_gap_pos s xy xd))
  have xe := (norm_test p s.from_contact _ _).mp ix.2
  have ye := (norm_test p s.from_contact _ _).mp iy.2
  have rx := (hr_member s ix).1
  have ry := (hr_member s iy).1
  have rd := (norm_square_fixed p sd).1
  obtain ⟨w,xw⟩ := p.product rx ry
  have ue := norm_trans p s.from_contact (norm_mul p nc sx xx (p.unit_right rx) xe) xe
  have we := norm_trans p s.from_contact (norm_mul p nc sx xw (p.unit_right rx) ye) xe
  have ve := norm_trans p s.from_contact (norm_mul p nc sy yy (p.unit_right ry) ye) ye
  obtain ⟨_,uy⟩ := p.product (product_axis xx) ry
  obtain ⟨_,vx⟩ := p.product (product_axis yy) rx
  obtain ⟨_,du⟩ := p.product rd (product_axis xx)
  obtain ⟨_,dw⟩ := p.product rd (product_axis xw)
  obtain ⟨_,dv⟩ := p.product rd (product_axis yy)
  have first := p.left_dist xd ux (ab du) uy
  have second := p.left_dist xd (p.associate (ab xw) xx (ab uy)) (ab dw)
    (p.associate xw yy (ab vx))
  have third := p.left_dist xd vx (ab dv) vy
  obtain ⟨_,uw⟩ := g.sum_exists p.origin (product_axis du) (product_axis dw)
  obtain ⟨_,uwv⟩ := g.sum_exists p.origin uw.1 (product_axis dv)
  have eq := g.cancel p.origin (add_chain p (add_chain p first uw second) uwv third) ar
  have de := p.unit_right rd
  have two := positive_below_add p s.from_contact (norm_mul p nc sd du de ue)
    (norm_mul p nc sd dw de we) uw dd
  exact eq ▸ positive_below_add p s.from_contact two (norm_mul p nc sd dv de ve) uwv zd

#print axioms hr_cube_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
