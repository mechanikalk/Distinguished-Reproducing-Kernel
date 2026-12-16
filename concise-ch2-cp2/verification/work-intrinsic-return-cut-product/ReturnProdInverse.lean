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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Intersect the principal cuts at the reciprocals of all strictly
    positive members. Values at or below zero impose no restriction. -/
def pm_reciprocal (Q : X → X → Prop) (e f o : X) (U : X → Prop) (y : X) :=
  Adjoint Q e f y y ∧
    ∀ x t, U x → NormLess Q e o x → Times Q e f x t e → NormBelow Q e f y t

theorem pm_recip_zero (s : Start Q e f o) : pm_reciprocal Q e f o U o :=
  ⟨adjoint_zero s.1.spine,fun _ _ _ ox xt => lub_le s (lub_pos_inv s ox xt)⟩

theorem pm_recip_bound (s : Start Q e f o) (ux : U x)
    (ox : NormLess Q e o x) (xt : Times Q e f x t e) :
    lub_upper Q e f (pm_reciprocal Q e f o U) t :=
  ⟨mc_right s (adjoint_zero s.1.spine) (lub_le s (lub_pos_inv s ox xt)),
    fun _ vy => vy.2 x t ux ox xt⟩

theorem pm_recip_pos (s : Start Q e f o) (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    mc_pos Q e f o (pm_reciprocal Q e f o U) := by
  have p := s.1.spine
  refine ⟨⟨⟨o,pm_recip_zero s⟩,?_,?_⟩,pm_recip_zero s⟩
  · obtain ⟨x,ux,ox⟩ := live
    obtain ⟨t,_,_,xt,_,_⟩ := p.two_sided_inverse (mc_fixed u.1 ux).1 (lub_live s ox)
    exact ⟨t,pm_recip_bound s ux ox xt⟩
  intro y
  exact ⟨fun vy => mc_in vy.1 vy,
    fun hy => ⟨hy.1,fun _ t ux ox xt => hy.2 t (pm_recip_bound s ux ox xt)⟩⟩

/-- Every upper bound is strictly positive. Its reciprocal is a
    positive member of the inverse cut. -/
theorem pm_recip_member (s : Start Q e f o) (live : pm_live Q e o U)
    (ua : lub_upper Q e f U a) :
    ∃ y, Times Q e f a y e ∧ pm_reciprocal Q e f o U y ∧ NormLess Q e o y := by
  have p := s.1.spine
  obtain ⟨l,ul,ol⟩ := live
  have oa := norm_strict_left p s.from_contact ol (ua.2 l ul)
  obtain ⟨y,_,_,ay,_,_⟩ := p.two_sided_inverse ua.1.1 (lub_live s oa)
  have oy := lub_pos_inv s oa ay
  exact ⟨y,ay,⟨mc_right s (adjoint_zero p) (lub_le s oy),
    fun x _ ux ox xt => (lub_inv_le s ox oa xt ay).mp (ua.2 x ux)⟩,oy⟩

theorem pm_recip_live (s : Start Q e f o) (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    pm_live Q e o (pm_reciprocal Q e f o U) := by
  obtain ⟨_,ua⟩ := u.1.2.1
  obtain ⟨y,_,vy,oy⟩ := pm_recip_member s live ua
  exact ⟨y,vy,oy⟩

theorem pm_recip_unit (s : Start Q e f o) :
    lub_upper Q e f (pm_raw Q e f o U (pm_reciprocal Q e f o U)) e := by
  have p := s.1.spine
  refine ⟨adjoint_unit p,?_⟩
  rintro z ⟨x,y,ux,ox,vy,_,xy⟩
  have rx := (product_axes xy).1
  rcases p.split rx with zero|nx
  · have eq := p.pin zero
    subst x
    have zo := p.incidence.rays.single xy (p.times_zero_left vy.1.1)
    exact zo.symm ▸ lub_le s (lub_unit_positive s)
  have lt := lub_lt s ox (fun eq => nx (eq ▸ p.origin))
  obtain ⟨t,_,_,xt,_,_⟩ := p.two_sided_inverse rx nx
  exact norm_mul p (unit_central (cx_ab s)) (lub_cone s ox) xy xt (vy.2 x t ux lt xt)

/-- If b bounds every raw product with the reciprocal cut, then b times
    each upper bound of U is again an upper bound of U. -/
theorem pm_recip_scale (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U)
    (top : lub_upper Q e f (pm_raw Q e f o U (pm_reciprocal Q e f o U)) b)
    (ua : lub_upper Q e f U a) (ba : Times Q e f b a c) : lub_upper Q e f U c := by
  have p := s.1.spine
  have fo := adjoint_zero p
  have oo := norm_refl p fo.1
  have ob := top.2 o ⟨o,o,u.2,oo,pm_recip_zero s,oo,p.times_zero_left fo.1⟩
  have oa := ua.2 o u.2
  have oc := pm_nonneg s ob oa ba
  refine ⟨mc_right s fo oc,?_⟩
  intro x ux
  have fx := mc_fixed u.1 ux
  rcases lub_total h s fx fo with xo|ox
  · exact norm_trans p s.from_contact xo oc
  obtain ⟨y,ay,vy,oy⟩ := pm_recip_member s live ua
  obtain ⟨z,xy⟩ := p.product fx.1 vy.1.1
  have zb := top.2 z ⟨x,y,ux,ox,vy,lub_le s oy,xy⟩
  have za := p.associate xy (cx_ab s ay) (p.unit_right fx.1)
  exact norm_mul p (unit_central (cx_ab s)) (lub_cone s oa) (cx_ab s za) (cx_ab s ba) zb

/-- A bound b strictly below one would permit every member of U to
    advance by the same positive step, (1-b) times a fixed live member.
    Iterating that step past an upper bound contradicts boundedness. -/
theorem pm_recip_least (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U)
    (top : lub_upper Q e f (pm_raw Q e f o U (pm_reciprocal Q e f o U)) b) :
    NormBelow Q e f e b := by
  have p := s.1.spine
  rcases lub_cases h s top.1 (adjoint_unit p) with be|eb
  · obtain ⟨d,sd,add⟩ := lub_le s be
    have od := hr_gap_pos s be add
    have fd := norm_square_fixed p sd
    obtain ⟨l,ul,ol⟩ := id live
    obtain ⟨w,dl⟩ := p.product fd.1 (mc_fixed u.1 ul).1
    have nw := p.product_nonzero (lub_live s od) (lub_live s ol) dl
    have ow := pm_nonneg s (lub_le s od) (lub_le s ol) dl
    apply False.elim
    apply mc_no_shift s bd u.1 (lub_lt s ow (fun eq => nw (eq ▸ p.origin)))
    intro x y ux xw
    refine (u.1.2.2 y).mpr
      ⟨(mc_fixed u.1 ux).add p (mc_right s (adjoint_zero p) ow) xw xw,?_⟩
    intro a ua
    obtain ⟨c,ba⟩ := p.product top.1.1 ua.1.1
    obtain ⟨t,da⟩ := p.product fd.1 ua.1.1
    have xc := (pm_recip_scale h s u live top ua ba).2 x ux
    have wt := norm_mul p (unit_central (cx_ab s)) sd dl da (ua.2 l ul)
    exact positive_below_add p s.from_contact xc wt xw (p.right_dist add ba da (p.unit_left ua.1.1))
  exact eb

theorem pm_recip_exact (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    pm_mul Q e f o U (pm_reciprocal Q e f o U) z ↔ mc_point Q e f e z := by
  have p := s.1.spine
  constructor
  · exact fun val => val.2 e (pm_recip_unit s)
  exact fun ze => ⟨mc_left s (adjoint_unit p) ze,fun _ top =>
    norm_trans p s.from_contact ze (pm_recip_least h s bd u live top)⟩

theorem pm_inverse (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    ∃ V, mc_pos Q e f o V ∧ pm_live Q e o V ∧
      ∀ z, pm_mul Q e f o U V z ↔ mc_point Q e f e z :=
  ⟨pm_reciprocal Q e f o U,pm_recip_pos s u live,pm_recip_live s u live,
    fun _ => pm_recip_exact h s bd u live⟩

#print axioms pm_reciprocal
#print axioms pm_recip_zero
#print axioms pm_recip_bound
#print axioms pm_recip_pos
#print axioms pm_recip_member
#print axioms pm_recip_live
#print axioms pm_recip_unit
#print axioms pm_recip_scale
#print axioms pm_recip_least
#print axioms pm_recip_exact
#print axioms pm_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
