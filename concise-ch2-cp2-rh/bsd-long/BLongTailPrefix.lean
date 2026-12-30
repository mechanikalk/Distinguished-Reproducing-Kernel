import BMagReturn
import BLongAfter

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

/-- A scan vanishes while each of its observed entries vanishes. -/
theorem blong_empty_prefix (w : rw_marked Q e o f M D P)
    (scan : BOScan Q e o F o n u) (nr : Within Q e o n r)
    (blank : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i r →
      F i y → SameRow Q y o) : SameRow Q u o := by
  refine scan (fun j z => Within Q e o j r → SameRow Q z o) (fun _ _ _ zo _ => zo) ?_ nr
  intro a b x y ha ih ab step br
  have xo := ih (within_trans w ⟨e,count_one w,ab⟩ br)
  obtain ⟨_,t,bt,xt⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w (rc_succ ha ab) am_refl))
  exact am_trans (am_rev ((rc_add_zero w (blank b t (rc_succ ha ab) (roc_live w ha ab) br bt)).mp xt)) xo

/-- No stride contributes through the last excluded multiple. -/
theorem blong_empty_at (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dr : am_mul Q e o d r m) (nm : Within Q e o n m)
    (read : BKAt Q e o (BLongAfter Q e o r) n d v) : SameRow Q v o := by
  refine blong_empty_prefix w read nm ?_
  intro i y _ _ im scan
  refine blong_empty_prefix w scan im ?_
  rintro j z _ _ jm (⟨q,hq,dq,qz⟩|⟨_,zo⟩)
  · have qr := be_order w hd nd hq hr dq dr jm
    rcases qz with ⟨_,zo⟩|⟨rq,_⟩
    · exact zo
    exact (read_no_back w rq qr).elim
  exact zo

/-- Above r the unspaced scan counts the excess over r. -/
theorem blong_excess (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hi : rc_count Q e o i) (ri : IntrinsicSum Q r i q)
    (scan : BOScan Q e o (BLongAfter Q e o r) o q u) : IntrinsicSum Q r u q := by
  have data := blong_after w hr
  refine rc_induct hi (fun j => ∀ b y, IntrinsicSum Q r j b →
    BOScan Q e o (BLongAfter Q e o r) o b y → IntrinsicSum Q r y b) ?_ ?_ q u ri scan
  · intro j jo b y rj read
    have rb := (rc_add_zero w jo).mp rj
    have br : Within Q e o b r := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev rb)⟩
    have yo := blong_empty_prefix w read br (fun a t ha na ar hit =>
      data.2.2 a a t o ha na am_refl hit (.inl ⟨ar,am_refl⟩))
    exact (rc_add_zero w yo).mpr rb
  intro j k hj ih jk b y rk read
  obtain ⟨a,rj⟩ := (an_group w).reversible.toProbeSum.total r j
  have ha := count_add w hr hj rj
  have ab := defect_assoc w rj jk rk
  obtain ⟨x,prior⟩ := bo_exists w data (rc_null am_refl) ha
  have be' : BLongAfter Q e o r b e := .inr ⟨⟨k,rc_succ hj jk,roc_live w hj jk,rk⟩,am_refl⟩
  exact az_rotate w (ih a x rj prior) (bk_next w data ha ab prior be' read) ab

#print axioms blong_empty_prefix
#print axioms blong_empty_at
#print axioms blong_excess
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
