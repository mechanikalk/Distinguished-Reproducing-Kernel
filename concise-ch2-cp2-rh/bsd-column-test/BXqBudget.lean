import BEAfter
import BEScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z N : X}
variable {F G : X → X → Prop}

/-- Bound the signed double totals at all positive endpoints through N
    by k copies of the square of their own endpoint. -/
def BXqBudget (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (N k : X) : Prop :=
  ∀ n u, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
    BOTotal Q e o F n u → BEBox Q e o e k n u

theorem bxq_agree (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (same : BOAgree Q e o F G)
    (old : BXqBudget Q e o F N k) : BXqBudget Q e o G N k := by
  intro n v hn nn nN obs
  obtain ⟨u,read⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  have uv := (bo_total_iff w data out).mpr same n u v hn nn read obs
  obtain ⟨x,d,y,eu,sq,kd,box⟩ := old n u hn nn nN read
  exact ⟨x,d,y,am_move w eu am_refl uv am_refl,sq,kd,box⟩

/-- Both interpolation endpoints are in the same prefix. The spacing
    itself is available as a multiplier on the new total. -/
theorem bxq_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hk : rc_count Q e o k) (old : BXqBudget Q e o F N k)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nN : Within Q e o n N)
    (obs : BKAt Q e o F n p v) : BEBox Q e o p k n v := by
  refine be_stride w data hp np (count_one w) hk (am_one_right w (cd_axis w hp)) hn nn ?_ obs
  rintro i u hi ⟨b,_,_,pi',bn,_⟩ read
  rcases hs_row_cases w i o with io|ni
  · have uo := bk_empty w io read
    exact ⟨o,o,o,am_move w am_one_left am_refl (am_rev uo) am_refl,
      am_move w am_zero_left (am_rev io) am_refl am_refl,
      am_zero_right w (cd_axis w hk),be_self w (rc_null am_refl)⟩
  have ib := be_mono w hi (be_pos w hp np) (am_one_right w (cd_axis w hi))
    (aq_comm w pi' (cd_axis w hi))
  exact old i u hi ni (within_trans w ib (within_trans w bn nN)) read

/-- The two spaced terms of the exact column removal each cost at
    most the original budget, independently of the prime. -/
theorem bxq_filter (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ha : Whole Q e o a)
    (box : Box Q e o a p) (rel : BEFilter Q e o p a F G)
    (hk : rc_count Q e o k) (kk : IntrinsicSum Q k k l) (lk : IntrinsicSum Q l k m)
    (old : BXqBudget Q e o F N k) : BXqBudget Q e o G N m := by
  have first := bk_stride w data hp np
  have second := bk_stride w first hp np
  have he := count_one w
  have pe := am_one_right w (cd_axis w hp)
  have once : BXqBudget Q e o (BKStride Q e o F p) N k := by
    intro n v hn nn nN obs
    exact be_shrink w hp np he hk hn (bo_signed w (bo_sum_data w first) obs) pe
      (bxq_stride w data hp np hk old hn nn nN obs)
  intro n t hn nn nN read
  obtain ⟨x,base⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨y,f1⟩ := (bo_sum_data w (bo_sum_data w first)).1 n hn nn
  obtain ⟨z,f2⟩ := (bo_sum_data w (bo_sum_data w second)).1 n hn nn
  obtain ⟨u,v,s,pz,ay,xu,tv⟩ := be_total w data out hp np ha rel hn nn base f1 f2 read
  have bu := be_factor w he pe pz (bxq_stride w first hp np hk once hn nn nN f2)
  obtain ⟨r,_,pk⟩ := cd_mul w hp hk
  have hv := whole_mul w ha (bo_signed w (bo_sum_data w first) f1) ay
  have bv := be_reduce w hp np he hk hn hv pe pk
    (be_times w box ay pk (bxq_stride w data hp np hk old hn nn nN f1))
  have bs := be_add w he hk hk (old n x hn nn nN base) bu xu kk
  exact be_diff w he (count_add w hk hk kk) hk bs bv tv lk

#print axioms BXqBudget
#print axioms bxq_agree
#print axioms bxq_stride
#print axioms bxq_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
