import BRcGain
import BRcWindow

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

/-- A global bound makes all sufficiently long intersections small
    at every endpoint, with no lower cutoff on the quotient. -/
theorem brc_long (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (bound : ∀ n z, rc_count Q e o n → BOTotal Q e o G n z → BEBox Q e o e r n z)
    (hk : rc_count Q e o k) :
    ∃ l, rc_count Q e o l ∧ ∀ j u H n z, BRcProduct Q e o t j u → Within Q e o l j →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      rc_count Q e o n → BOTotal Q e o H n z → BEBox Q e o k e n z := by
  obtain ⟨a,ha,rk⟩ := cd_mul w hr hk
  obtain ⟨l,hl,da⟩ := cd_mul w hd ha
  refine ⟨l,hl,?_⟩
  intro j u H n z prod lj more hn read
  obtain ⟨_,hu,nu⟩ := brc_data w prod
  obtain ⟨c,_,un⟩ := cd_mul w hu hn
  have nc := be_mono w hn (be_pos w hu nu) (am_one_right w (cd_axis w hn))
    (aq_comm w un (cd_axis w hn))
  have out := (bo_layer w (bfs_keep w (bu_data w (bu_law w hA hB hh)) (bic_test w hu)) more).2
  exact be_reduce w hr nr hk (count_one w) hn (bo_signed w (bo_sum_data w out) read) rk
    (am_one_right w (cd_axis w hr))
    (brc_length w hA hB hh hd nd ds gap path (count_one w) hr hn
      (fun m x hm _ => bound m x hm) prod ha (am_one_right w (cd_axis w ha)) da lj un more hn nc read)


/-- Raising the threshold preserves the earlier demand. -/
theorem brc_earlier (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hc : rc_count Q e o c) (bc : Within Q e o b c)
    (late : BRcWindow Q e o c u n) : BRcWindow Q e o b u n := by
  intro x y v uu xb four
  have hx := count_mul w hu hu uu
  obtain ⟨r,_,xr⟩ := cd_mul w hx hc
  exact within_trans w (be_mono w hx bc xb xr) (late x r v uu xr four)

#print axioms brc_long
#print axioms brc_earlier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
