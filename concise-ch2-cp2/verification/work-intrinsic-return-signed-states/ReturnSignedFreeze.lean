import ReturnBallRecord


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

/-- If a bounded state contains every translate by a positive step d,
    dividing the available width by d bounds *all* marks. No procedure
    finding a mark beyond any given scalar is needed. -/
theorem sd_no_shift (s : Start Q e f o) (nh : hr_unbounded Q e f)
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
  apply nh t (nr_fixed_div p (cx_ab s) fd fw nd dt)
  intro i mi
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
  exact (norm_mul_iff p (unit_central (cx_ab s)) sd nd di dt).mp kw

/-- A negative upper bound on the sums would shift the original cut
    into itself by a positive step. Thus zero is its least upper bound. -/
theorem sd_inv (h : rf_law Q e o) (s : Start Q e f o)
    (nh : hr_unbounded Q e f) (u : mc_state Q e f U) :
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
    apply sd_no_shift s nh u (hr_gap_pos s lt td)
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

#print axioms sd_no_shift
#print axioms sd_inv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
