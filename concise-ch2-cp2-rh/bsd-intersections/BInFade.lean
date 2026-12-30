import BInThin
import BInStack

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The decomposition of a divisor pass into the last entry and the
    proper divisors survives any number of further divisor passes.
    If the first part fades, either remaining test gives the same answer. -/
theorem bin_fade_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (jk : IntrinsicSum Q j e k) (prev : BOFades Q e o F j) :
    BOFades Q e o (BInPass Q e o F) j ↔ BOFades Q e o F k := by
  obtain ⟨R,path,thin⟩ := prev
  have aux := bin_data w data
  have joint : BOData Q e o R ∧ ∃ U, BORepeat Q e o (BInPass Q e o F) j U ∧
      ∀ n a b c, rc_count Q e o n → ¬ SameRow Q n o →
        R n a → U n b → BODiv Q e o R n c → IntrinsicSum Q a b c := by
    refine path (fun j S => BOData Q e o S ∧ ∃ U, BORepeat Q e o (BInPass Q e o F) j U ∧
      ∀ n a b c, rc_count Q e o n → ¬ SameRow Q n o →
        S n a → U n b → BODiv Q e o S n c → IntrinsicSum Q a b c) ?_ ?_
    · exact fun _ jo => ⟨data,_,bo_begin jo,fun _ _ _ _ => bin_add w data⟩
    rintro _ _ S ⟨src,U,old,add⟩ step
    have out := (bo_layer w aux old).2
    refine ⟨bo_repeat_data w src,_,bo_more old step,?_⟩
    intro n a b c _ _ left mid right
    exact bsp_diff_scan (F:=BODiv Q e o S) w out src
      (fun i x y z hi ni fx gy hz => add i z y x hi ni hz gy fx) right mid left
  obtain ⟨src,U,old,add⟩ := joint
  have first := bo_replace w aux aux (fun n _ _ hn nn =>
    aux.2.2 n n _ _ hn nn am_refl) old am_refl
  have last := bo_replace w data data (fun n _ _ hn nn =>
    data.2.2 n n _ _ hn nn am_refl) (bo_more path jk) am_refl
  exact first.trans ((bin_thin w src (bo_layer w aux old).2 (bo_repeat_data w src) add thin).trans
    last.symm)

/-- Transfer the number of proper-divisor passes to the ordinary
    depth. Each intermediate comparison uses a strictly earlier test. -/
theorem bin_fade_shift (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (path : BInStack Q e o F i G)
    (hj : rc_count Q e o j) (ij : IntrinsicSum Q i j k)
    (prev : ∀ l, rc_count Q e o l → Smaller Q e o l k → BOFades Q e o F l) :
    BOFades Q e o G j ↔ BOFades Q e o F k := by
  refine (path (fun a U => rc_count Q e o a ∧ BOData Q e o U ∧
    ∀ j k, rc_count Q e o j → IntrinsicSum Q a j k →
      (∀ l, rc_count Q e o l → Smaller Q e o l k → BOFades Q e o F l) →
      (BOFades Q e o U j ↔ BOFades Q e o F k)) ?_ ?_).2.2 j k hj ij prev
  · intro a ao
    refine ⟨rc_null ao,data,?_⟩
    intro j k _ aj _
    have jk := (rc_add_zero w ao).mp (an_swap w aj)
    constructor
    · rintro ⟨U,walk,thin⟩
      exact ⟨U,bsp_index w walk jk,thin⟩
    rintro ⟨U,walk,thin⟩
    exact ⟨U,bsp_index w walk (am_rev jk),thin⟩
  rintro a b U ⟨ha,src,ih⟩ ab
  refine ⟨rc_succ ha ab,bin_data w src,?_⟩
  intro j k hj bj earlier
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,jp⟩ := plus j e
  obtain ⟨l,aj⟩ := plus a j
  have ap := az_rotate w ab (an_swap w jp) bj
  have lk := (rc_add_step w jp aj).mp ap
  have lt : Smaller Q e o l k := ⟨e,count_one w,am_one_live w,lk⟩
  have lower : ∀ t, rc_count Q e o t → Smaller Q e o t l → BOFades Q e o F t := by
    rintro t ht ⟨u,hu,_,tu⟩
    exact earlier t ht (bh_then w ⟨u,hu,tu⟩ lt)
  have pass := (ih j l hj aj lower).mpr (earlier l (count_add w ha hj aj) lt)
  exact (bin_fade_step w src jp pass).trans (ih p k (rc_succ hj jp) ap earlier)

theorem bin_fade (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (path : BInStack Q e o F i G)
    (prev : ∀ j, rc_count Q e o j → Smaller Q e o j i → BOFades Q e o F j) :
    BOThin Q e o G ↔ BOFades Q e o F i := by
  have out := (bin_layer w data path).2
  have base : BOFades Q e o G o ↔ BOThin Q e o G :=
    bo_replace w out out (fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl)
      (bo_begin am_refl) am_refl
  exact base.symm.trans (bin_fade_shift w data path (rc_null am_refl)
    ((rc_add_zero w am_refl).mpr am_refl) prev)

#print axioms bin_fade_step
#print axioms bin_fade_shift
#print axioms bin_fade
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
