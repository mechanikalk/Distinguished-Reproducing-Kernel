import SignedTrace
import RowDepth
import ReturnOrderPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

variable {I J : X → Prop}

/-- Start on all names with the traces of the unit and the input.
    Each strict contact cut advances one pair of scalar readings.
    Only their sum and product data occur in the update. -/
def hs_trace_run (Q : X → X → Prop) (e o t n : X) (I : X → Prop) (d u v : X) :=
  ∀ W : (X → Prop) → X → X → X → Prop,
    (∀ a b, SameRow Q a o → IntrinsicSum Q e e b → W (fun _ => True) a b t) →
    (∀ A B a b i j k x y, W A a i j → rd_cut Q A B → IntrinsicSum Q a e b →
      am_mul Q e o n i x → am_mul Q e o t j y → IntrinsicSum Q x k y → W B b j k) →
    W I d u v

/-- A local cut can empty the remaining names early. Count only
    lengths for which no branch permits another strict cut. -/
def hs_cut_trace (Q : X → X → Prop) (e o t n u : X) :=
  ∃ I d a b, rd_terminal Q e o d ∧ hs_trace_run Q e o t n I d a b ∧ SameRow Q a u

theorem hs_run_power (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (h : hs_trace_run Q e o t n I d u v) :
    ∃ a b, rpow_at Q e o q d a ∧ am_mul Q e o q a b ∧
      hs_trace Q e o a u ∧ hs_trace Q e o b v := by
  have rq := am_star_axis w qp
  refine h (fun _ c i j => ∃ a b, rpow_at Q e o q c a ∧ am_mul Q e o q a b ∧
    hs_trace Q e o a i ∧ hs_trace Q e o b j) ?_ ?_
  · intro a b ao ee
    exact ⟨e,q,rpow_null rq ao am_refl,am_one_right w rq,⟨e,am_star_one,ee⟩,⟨p,qp,qt⟩⟩
  rintro A B a b i j k x y ⟨r,s,ar,qr,ri,sj⟩ _ ab ni tj xk
  obtain ⟨c,qs,_⟩ := am_total w rq s
  obtain ⟨l,cl⟩ := hs_trace_total w (am_closed w qs (hs_trace_axis w sj).1)
  have xl := hs_trace_step w qp qt qn qr qs ri sj cl ni tj
  exact ⟨s,c,rpow_succ ar ab qr,qs,sj,
    hs_trace_move w cl am_refl ((an_group w).cancel xl xk am_refl)⟩

/-- No choices of new names or arithmetic operations are required
    as data. A run exists for every attained depth. -/
theorem hs_run_exists (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (h : rd_depth Q e o I d) : ∃ u v, hs_trace_run Q e o t n I d u v := by
  have rq := am_star_axis w qp
  have rp := am_star_axis w (am_star_rev w qp)
  refine h (fun A a => ∃ i j, hs_trace_run Q e o t n A a i j) ?_ ?_
  · intro a ao
    obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
    exact ⟨b,t,fun _ start _ => start a b ao ee⟩
  rintro A B a b ⟨i,j,run⟩ cut ab
  obtain ⟨r,s,_,qr,ri,sj⟩ := hs_run_power w qp qt qn run
  obtain ⟨c,qs,_⟩ := am_total w rq s
  obtain ⟨k,ck⟩ := hs_trace_total w (am_closed w qs (hs_trace_axis w sj).1)
  obtain ⟨x,ni,_⟩ := am_total w (am_closed w qn rp) i
  obtain ⟨y,tj,_⟩ := am_total w (an_sum_axis w rq rp qt) j
  have xk := hs_trace_step w qp qt qn qr qs ri sj ck ni tj
  exact ⟨j,k,fun W start step => step A B a b i j k x y (run W start step) cut ab ni tj xk⟩

/-- The stopping test picks out the cube without naming a power
    in the definition of the run. -/
theorem hs_cut_trace_iff (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (cube : hs_cube Q e o q r) :
    hs_cut_trace Q e o t n u ↔ hs_trace Q e o r u := by
  obtain ⟨a,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨c,qq,qc⟩ := cube
  have target := rpow_succ (rpow_succ (rpow_one w (am_star_axis w qp)) ee qq) ae qc
  constructor
  · rintro ⟨A,d,i,j,done,run,iu⟩
    obtain ⟨s,_,pwr,_,su,_⟩ := hs_run_power w qp qt qn run
    have db := (rd_terminal_iff w ee ae).mp done
    exact hs_trace_move w su (rpow_congr w pwr target am_refl db) iu
  intro ru
  have done : rd_terminal Q e o b := (rd_terminal_iff w ee ae).mpr am_refl
  obtain ⟨A,depth⟩ := done.1
  obtain ⟨i,j,run⟩ := hs_run_exists w qp qt qn depth
  obtain ⟨s,_,pwr,_,si,_⟩ := hs_run_power w qp qt qn run
  have iu := hs_trace_unique w si ru (rpow_unique w pwr target)
  exact ⟨A,b,i,j,done,run,iu⟩

#print axioms hs_trace_run
#print axioms hs_cut_trace
#print axioms hs_run_power
#print axioms hs_run_exists
#print axioms hs_cut_trace_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
