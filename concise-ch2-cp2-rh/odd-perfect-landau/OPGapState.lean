import OPGapReflection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The two gaps and the excess of the coordinate sum over the
    input obey k² = 2uv + 1. -/
def OPGapState (Q : X → X → Prop) (e o u v k : X) : Prop :=
  ∃ i j l, am_mul Q e o k k i ∧ am_mul Q e o u v j ∧
    IntrinsicSum Q j j l ∧ IntrinsicSum Q l e i

/-- Fix u and increase b to k. Either the difference or the sum
    is 2u. Add the other one to the second gap. -/
def OPGapStep (Q : X → X → Prop) (e o u v b y k : X) : Prop :=
  ∃ a s, IntrinsicSum Q u u a ∧ rc_count Q e o s ∧ IntrinsicSum Q v s y ∧
    ((IntrinsicSum Q a b k ∧ IntrinsicSum Q k b s) ∨
     (IntrinsicSum Q k b a ∧ IntrinsicSum Q b s k))

theorem op_gap_read (w : rw_marked Q e o f M D P)
    (kk : am_mul Q e o k k i) (uv : am_mul Q e o u v j) (jj : IntrinsicSum Q j j l) :
    OPGapState Q e o u v k ↔ IntrinsicSum Q l e i := by
  constructor
  · rintro ⟨a,b,c,ka,ub,bc,ce⟩
    have bj := am_congr w ub uv am_refl am_refl
    have cl := (an_group w).single ((ag_rows w bj bj am_refl).mp bc) jj
    exact (ag_rows w cl am_refl (am_congr w ka kk am_refl am_refl)).mp ce
  exact fun le => ⟨i,j,l,kk,uv,jj,le⟩

theorem op_gap_swap (w : rw_marked Q e o f M D P) (hv : rc_count Q e o v)
    (state : OPGapState Q e o u v k) : OPGapState Q e o v u k := by
  obtain ⟨i,j,l,kk,uv,jj,le⟩ := state
  exact ⟨i,j,l,kk,aq_comm w uv (cd_axis w hv),jj,le⟩

/-- The two orientations of a difference of squares. -/
theorem op_gap_difference (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (ha : rc_count Q e o a) (hk : rc_count Q e o k)
    (ba : IntrinsicSum Q b a k) (kb : IntrinsicSum Q k b s)
    (bb : am_mul Q e o b b x) (as' : am_mul Q e o a s y) (kk : am_mul Q e o k k z) :
    IntrinsicSum Q x y z := by
  obtain ⟨p,_,bk⟩ := cd_mul w hb hk
  obtain ⟨q,_,bd⟩ := cd_mul w hb ha
  obtain ⟨r,_,ka⟩ := cd_mul w hk ha
  have xq := ag_distrib w ba bb bd bk
  have pr := ag_distrib w ba (aq_comm w bk (cd_axis w hk)) ka kk
  have qr := ad_right w (an_group w) (an_swap w kb) bd ka
    (aq_comm w as' (cd_axis w (count_add w hk hb kb)))
  exact az_rotate w xq qr pr

theorem op_gap_delta (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (ha : rc_count Q e o a) (hs : rc_count Q e o s)
    (hk : rc_count Q e o k)
    (change : (IntrinsicSum Q a b k ∧ IntrinsicSum Q k b s) ∨
      (IntrinsicSum Q k b a ∧ IntrinsicSum Q b s k))
    (bb : am_mul Q e o b b x) (as' : am_mul Q e o a s y) (kk : am_mul Q e o k k z) :
    IntrinsicSum Q x y z := by
  rcases change with ⟨ab,kb⟩|⟨kb,bs⟩
  · exact op_gap_difference w hb ha hk (an_swap w ab) kb bb as' kk
  exact op_gap_difference w hb hs hk bs kb bb (aq_comm w as' (cd_axis w hs)) kk

#print axioms OPGapState
#print axioms OPGapStep
#print axioms op_gap_read
#print axioms op_gap_swap
#print axioms op_gap_difference
#print axioms op_gap_delta
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
