import ReturnMacAdd
import ReturnMacDense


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


/-- Reflect every upper bound of the cut in the origin. -/
def mc_neg (Q : X → X → Prop) (e f o : X) (U : X → Prop) (x : X) :=
  ∃ b, lub_upper Q e f U b ∧ Plus Q e f x b o

theorem mc_neg_compare (s : Start Q e f o) (xb : Plus Q e f x b o)
    (ya : Plus Q e f y a o) : NormBelow Q e f x a ↔ NormBelow Q e f y b := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr xb).1
  have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr ya).1
  obtain ⟨_,xy⟩ := g.sum_exists p.origin rx ry
  exact (norm_add_iff p (g.commute p.origin xy) ya).symm.trans (norm_add_iff p xy xb)

/-- Reflecting a member gives an upper bound of the reflected cut. -/
theorem mc_neg_upper (s : Start Q e f o) (u : mc_state Q e f U)
    (ux : U x) (xb : Plus Q e f x b o) : lub_upper Q e f (mc_neg Q e f o U) b := by
  refine ⟨cx_negative_fixed s.1.spine (mc_fixed u ux) xb,?_⟩
  rintro y ⟨a,ua,ya⟩
  exact (mc_neg_compare s xb ya).mp (ua.2 x ux)

theorem mc_neg_state (s : Start Q e f o) (u : mc_state Q e f U) :
    mc_state Q e f (mc_neg Q e f o U) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  refine ⟨?_,?_,?_⟩
  · obtain ⟨b,ub⟩ := u.2.1
    obtain ⟨x,_,bx⟩ := cx_mirror p ub.1
    exact ⟨x,b,ub,g.commute p.origin bx⟩
  · obtain ⟨x,ux⟩ := u.1
    obtain ⟨b,_,xb⟩ := cx_mirror p (mc_fixed u ux)
    exact ⟨b,mc_neg_upper s u ux xb⟩
  intro x
  constructor
  · rintro ⟨b,ub,xb⟩
    exact mc_in (cx_negative_fixed p ub.1 (g.commute p.origin xb)) ⟨b,ub,xb⟩
  rintro ⟨fx,cut⟩
  obtain ⟨b,fb,xb⟩ := cx_mirror p fx
  refine ⟨b,⟨fb,?_⟩,xb⟩
  intro a ua
  obtain ⟨y,_,ay⟩ := cx_mirror p (mc_fixed u ua)
  exact (mc_neg_compare s ay xb).mpr (cut y (mc_neg_upper s u ua ay))

/-- Reflection is involutive already at the level of the order. -/
theorem mc_neg_neg (s : Start Q e f o) (u : mc_state Q e f U) :
    mc_neg Q e f o (mc_neg Q e f o U) x ↔ U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨b,ub,xb⟩
    refine (u.2.2 x).mpr ⟨cx_negative_fixed p ub.1 (g.commute p.origin xb),?_⟩
    intro a ua
    obtain ⟨y,_,ay⟩ := cx_mirror p ua.1
    have ya := g.commute p.origin ay
    exact (mc_neg_compare s xb ya).mpr (ub.2 y ⟨a,ua,ya⟩)
  intro ux
  obtain ⟨b,_,xb⟩ := cx_mirror p (mc_fixed u ux)
  exact ⟨b,mc_neg_upper s u ux xb,xb⟩

/-- An inhabited bounded state cannot contain every translate of its
    members by a fixed positive step. A mark beyond the available
    width divided by the step would send one member past the bound. -/
theorem mc_no_shift (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) (od : NormLess Q e o d)
    (shift : ∀ x y, U x → Plus Q e f x d y → U y) : False := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨x,ux⟩ := u.1
  obtain ⟨b,ub⟩ := u.2.1
  have fx := mc_fixed u ux
  have sd := lub_cone s (lub_le s od)
  have fd := norm_square_fixed p sd
  have nd := lub_live s od
  obtain ⟨w,xw⟩ := g.solve p.origin fx.1 ub.1.1
  have fw := norm_fixed_gap p fx ub.1 xw
  obtain ⟨t,_,dt,_⟩ := p.divide_left fd.1 nd fw.1
  obtain ⟨i,mi,ti⟩ := mc_mark_above s bd (nr_fixed_div p (cx_ab s) fd fw nd dt)
  have walk : ∃ k y, Times Q e f d i k ∧ Plus Q e f x k y ∧ U y := by
    refine mi.induction (fun j => ∃ k y, Times Q e f d j k ∧ Plus Q e f x k y ∧ U y) ?_ ?_
    · intro z hz
      have eq := p.pin hz
      subst z
      exact ⟨o,x,p.times_zero_right fd.1,g.plus_zero fx.1 p.origin,ux⟩
    rintro a c _ ⟨k,y,da,xk,uy⟩ next
    have ae := (p.incidence.projective_plus p.moves _ _ _).mp next
    obtain ⟨l,dc⟩ := p.product fd.1 ae.1
    have kd := p.left_dist ae da (p.unit_right fd.1) dc
    obtain ⟨z,yd⟩ := g.sum_exists p.origin xk.1 fd.1
    exact ⟨l,z,dc,add_chain p xk kd yd,shift y z uy yd⟩
  obtain ⟨_,y,di,xk,uy⟩ := walk
  have kw := (norm_add_iff p xk xw).mp (ub.2 y uy)
  exact lub_absurd s ti ((norm_mul_iff p (unit_central (cx_ab s)) sd nd di dt).mp kw)

/-- A negative upper bound on the sums would shift the original cut
    into itself by a positive step. Thus zero is its least upper bound. -/
theorem mc_sum_inv (h : rf_law Q e o) (s : Start Q e f o)
    (bd : hr_bounded Q e f) (u : mc_state Q e f U) :
    mc_sum Q e f U (mc_neg Q e f o U) x ↔ mc_point Q e f o x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fo := adjoint_zero p
  constructor
  · intro sum
    refine sum.2 o ⟨fo,?_⟩
    rintro z ⟨a,b,ua,⟨c,uc,bc⟩,ab⟩
    exact (norm_add_iff p (g.commute p.origin ab) bc).mpr (uc.2 a ua)
  intro xo
  refine ⟨mc_left s fo xo,?_⟩
  intro t top
  rcases lub_cases h s top.1 fo with lt|ot
  · obtain ⟨d,fd,td⟩ := cx_mirror p top.1
    apply False.elim
    apply mc_no_shift s bd u (hr_gap_pos s lt td)
    intro a y ua ad
    refine (u.2.2 y).mpr ⟨(mc_fixed u ua).add p fd ad ad,?_⟩
    intro b ub
    obtain ⟨c,fc,bc⟩ := cx_mirror p ub.1
    have cb := g.commute p.origin bc
    obtain ⟨k,ca⟩ := g.sum_exists p.origin fc.1 (mc_fixed u ua).1
    have kt := top.2 k ⟨a,c,ua,⟨b,ub,cb⟩,g.commute p.origin ca⟩
    obtain ⟨_,kd⟩ := g.sum_exists p.origin ca.1 fd.1
    exact (norm_add_iff p (add_chain p ca ad kd) cb).mp
      ((norm_add_iff p (g.commute p.origin kd) (g.commute p.origin td)).mpr kt)
  exact norm_trans p s.from_contact xo ot

theorem mc_sum_inv_left (h : rf_law Q e o) (s : Start Q e f o)
    (bd : hr_bounded Q e f) (u : mc_state Q e f U) :
    mc_sum Q e f (mc_neg Q e f o U) U x ↔ mc_point Q e f o x :=
  (mc_sum_comm s).trans (mc_sum_inv h s bd u)

#print axioms mc_neg
#print axioms mc_neg_compare
#print axioms mc_neg_upper
#print axioms mc_neg_state
#print axioms mc_neg_neg
#print axioms mc_no_shift
#print axioms mc_sum_inv
#print axioms mc_sum_inv_left
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
