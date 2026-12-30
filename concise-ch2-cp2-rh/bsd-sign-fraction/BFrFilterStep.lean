import BFrFilterScan
import BFrStride

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- A stride by p > 1 at any endpoint up to n only reads indices below n.
    Multiplying the resulting first sum by p keeps the same linear bound. -/
theorem bfr_filter_take (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (old : ∀ i x y, rc_count Q e o i → Smaller Q e o i n →
      BOScan Q e o (BSmSize Q e o F) o i x → am_mul Q e o k i y → Within Q e o x y)
    (hj : rc_count Q e o j) (jn : Within Q e o j n)
    (read : BOScan Q e o (BSmSize Q e o (BKStride Q e o F p)) o j x)
    (px : am_mul Q e o p x u) (kj : am_mul Q e o k j v) : Within Q e o u v := by
  obtain ⟨i,t,hi,pi',tj,first⟩ := bfr_stride w src hp np hj read
  have lt : Smaller Q e o i n := by
    rcases hs_row_cases w i o with io|ni
    · exact ⟨n,hn,nn,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
    exact bh_up w (cd_drop w hi hp (aq_live w pi' np ni)
      (aq_comm w pi' (cd_axis w hi)) ne) (within_trans w tj jn)
  obtain ⟨a,ha,ki⟩ := cd_mul w hk hi
  obtain ⟨b,_,pa⟩ := cd_mul w hp ha
  exact within_trans w (be_mono w hp (old i x a hi lt first ki) px pa)
    (be_mono w hk tj (packet_commute w pi' ki pa) kj)

/-- Apply the preceding comparison again at the endpoint of the outer
    stride. This keeps both occurrences of p in the second bound. -/
theorem bfr_filter_step (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hk : rc_count Q e o k)
    (old : ∀ i x y, rc_count Q e o i → Smaller Q e o i n →
      BOScan Q e o (BSmSize Q e o F) o i x → am_mul Q e o k i y → Within Q e o x y)
    (first : BOScan Q e o (BSmSize Q e o (BKStride Q e o F p)) o n y)
    (second : BOScan Q e o (BSmSize Q e o (BKStride Q e o (BKStride Q e o F p) p)) o n z)
    (py' : am_mul Q e o p y u) (pz : am_mul Q e o p z v) (pv : am_mul Q e o p v r)
    (kn : am_mul Q e o k n s) : Within Q e o u s ∧ Within Q e o r s := by
  refine ⟨bfr_filter_take w src hp np ne hn nn hk old hn (bo_inside w) first py' kn,?_⟩
  obtain ⟨j,t,hj,pj,tn,read⟩ := bfr_stride w (bk_stride w src hp np) hp np hn second
  have jt := be_mono w hj (be_pos w hp np) (am_one_right w (cd_axis w hj))
    (aq_comm w pj (cd_axis w hj))
  obtain ⟨a,ha,kj⟩ := cd_mul w hk hj
  obtain ⟨b,_,pa⟩ := cd_mul w hp ha
  have tight := bfr_filter_take w src hp np ne hn nn hk old hj (within_trans w jt tn) read pz kj
  exact within_trans w (be_mono w hp tight pv pa)
    (be_mono w hk tn (packet_commute w pj kj pa) kn)

#print axioms bfr_filter_take
#print axioms bfr_filter_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
