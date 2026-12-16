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

theorem hr_positive_add (s : Start Q e f o) (od : NormLess Q e o d)
    (ad : Plus Q e f a d b) : NormLess Q e a b :=
  lub_lt s ⟨_,lub_cone s (lub_le s od),ad⟩
    ((norm_strict s.1.spine ad).mpr (lub_live s od))

/-- Two further halvings make three widths strictly smaller than
    any prescribed positive displacement. -/
theorem hr_short (s : Start Q e f o) (bound : hr_bounded Q e f)
    (chain : dy_chain Q e o D) (od : NormLess Q e o d) :
    ∃ x y r z t, D x y ∧ Plus Q e f x r y ∧ Plus Q e f r r z ∧
      Plus Q e f z r t ∧ NormLess Q e t d := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fd := norm_square_fixed p (lub_cone s (lub_le s od))
  obtain ⟨v,_,_,dv,_,_⟩ := p.two_sided_inverse fd.1 (lub_live s od)
  obtain ⟨i,mi,vi⟩ := bound v (norm_square_fixed p (lub_cone s (lub_le s (lub_pos_inv s od dv))))
  obtain ⟨a,b,w,m,ab,aw,wm,mm,em,im⟩ := hr_span s chain mi
  have om := norm_strict_left p s.from_contact (lub_unit_positive s) em
  have ow := lub_pos_inv s om (cx_ab s wm)
  have wd := (lub_inv_le s ow od wm dv).mpr (norm_trans p s.from_contact vi im)
  obtain ⟨a',b',i',half⟩ := chain.2.2.2 a b ab
  obtain ⟨z,az,zz⟩ := hr_half s half aw
  obtain ⟨j,mj,m2,zj⟩ := hr_double s zz mm wm
  obtain ⟨x,y,xy,again⟩ := chain.2.2.2 a' b' i'
  obtain ⟨r,xr,rr⟩ := hr_half s again az
  obtain ⟨k,_,j2,rk⟩ := hr_double s rr mj zj
  have oj := norm_strict_left p s.from_contact om (lub_le s (hr_positive_add s om m2))
  have ok := norm_strict_left p s.from_contact oj (lub_le s (hr_positive_add s oj j2))
  have or' := lub_pos_inv s ok (cx_ab s rk)
  have rz := hr_positive_add s or' rr
  have fz := norm_square_fixed p (lub_cone s (lub_le s (lub_pos_inv s oj (cx_ab s zj))))
  obtain ⟨t,zr⟩ := g.sum_exists p.origin fz.1 (product_axes rk).1
  have tw := (lim_plus s fz fz zr zz (norm_refl p fz.1)).2 rz
  exact ⟨x,y,r,z,t,xy,xr,rr,zr,norm_strict_left p s.from_contact tw wd⟩

#print axioms hr_positive_add
#print axioms hr_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
