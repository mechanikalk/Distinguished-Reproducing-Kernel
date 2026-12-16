import ReturnProdBase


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



/-- A nonnegative multiplier also sends a negative member into the
    product cut. Such a product lies below the included zero. -/
theorem pm_dist_factor (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (w : mc_pos Q e f o W)
    (ux : U x) (wy : W y) (oy : NormBelow Q e f o y)
    (xy : Times Q e f x y z) : pm_mul Q e f o U W z := by
  have p := s.1.spine
  rcases lub_total h s (adjoint_zero p) (mc_fixed u.1 ux) with ox|xo
  · exact pm_intro s ux ox wy oy xy
  have uw := pm_pos s u w
  exact mc_down s uw.1 uw.2 (norm_mul p (unit_central (cx_ab s)) (lub_cone s oy)
    (cx_ab s xy) (p.times_zero_right (product_axes xy).2) xo)

/-- For two raw products use the larger of their two multipliers.
    Their sum then lies below one product using that common multiplier. -/
theorem pm_dist_join (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (ua : pm_raw Q e f o U W a) (vb : pm_raw Q e f o V W b)
    (ab : Plus Q e f a b c) :
    ∃ z, pm_raw Q e f o (mc_sum Q e f U V) W z ∧ NormBelow Q e f c z := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  obtain ⟨x,i,ux,ox,wi,oi,xi⟩ := ua
  obtain ⟨y,j,vy,oy,wj,oj,yj⟩ := vb
  have fi := mc_fixed w.1 wi
  have fj := mc_fixed w.1 wj
  have common : ∃ k, W k ∧ NormBelow Q e f o k ∧ NormBelow Q e f i k ∧ NormBelow Q e f j k := by
    rcases lub_total h s fi fj with ij|ji
    · exact ⟨j,wj,oj,ij,norm_refl p fj.1⟩
    exact ⟨i,wi,oi,norm_refl p fi.1,ji⟩
  obtain ⟨k,wk,ok,ik,jk⟩ := common
  have rk := (mc_fixed w.1 wk).1
  have rx := (mc_fixed u.1 ux).1
  have ry := (mc_fixed v.1 vy).1
  obtain ⟨t,xy⟩ := g.sum_exists p.origin rx ry
  obtain ⟨z,tk⟩ := p.product xy.1 rk
  obtain ⟨_,xk⟩ := p.product rx rk
  obtain ⟨_,yk⟩ := p.product ry rk
  have ot := positive_below_add p s.from_contact ox oy
    (g.plus_zero (zero_axis p.origin) p.origin) xy
  exact ⟨z,⟨t,k,mc_sum_intro s u.1 v.1 ux vy xy,ot,wk,ok,tk⟩,
    positive_below_add p s.from_contact (norm_mul p nc (lub_cone s ox) xi xk ik)
      (norm_mul p nc (lub_cone s oy) yj yk jk) ab (p.right_dist xy xk yk tk)⟩

theorem pm_dist_backward (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) (w : mc_pos Q e f o W)
    (sum : mc_sum Q e f (pm_mul Q e f o U W) (pm_mul Q e f o V W) x) :
    pm_mul Q e f o (mc_sum Q e f U V) W x := by
  refine ⟨sum.1,?_⟩
  intro b up
  apply sum.2 b
  apply (mc_sum_raw_upper s (pm_fixed (U:=U) (V:=W) s) (pm_fixed (U:=V) (V:=W) s)).mpr
  refine ⟨up.1,?_⟩
  rintro c ⟨_,_,ua,vb,ab⟩
  obtain ⟨z,raw,cz⟩ := pm_dist_join h s u v w ua vb ab
  exact norm_trans s.1.spine s.from_contact cz (up.2 z raw)

#print axioms pm_dist_factor
#print axioms pm_dist_join
#print axioms pm_dist_backward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
