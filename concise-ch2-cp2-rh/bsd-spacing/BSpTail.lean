import BSpLayer
import BSpTailStack

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {G : X → X → Prop}
variable {e o f A B h i j t : X}

/-- Fix a layer and a multiplier t. Temporarily add all small divisors
    to the multiplier to find an interval. The negative contributions
    on each such interval are measured on the original fixed row. -/
theorem bsp_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (nj : ¬ SameRow Q j o) (fade : BOFades Q e o G j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BATail Q e o (BSpRough Q e o t G) := by
  obtain ⟨hh,⟨q,pair,_,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have atOne : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have one := bk_unit w atOne path
  have src := bsp_rough_data w data ht nt
  have blocks : ∀ a m, IntrinsicSum Q e e a → am_mul Q e o a a m →
      ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
        ∃ n, BAInterval Q e o (BSpRough Q e o t G) m b n := by
    intro a m two four b hb nb
    have ha := rc_succ (count_one w) two
    have na := ri_two_live w two
    obtain ⟨d,hd,nd,cover⟩ := count_common_multiple w hb
    obtain ⟨u,hu,td⟩ := cd_mul w ht hd
    have nu := aq_live w td nt nd
    have test := bsp_layer w hA hB mask path fade hu nu
    have out := bsp_rough_data w data hu nu
    have unit := bsp_rough_one w hu nu one
    refine bsp_tail_interval w two four src out unit ?_ ?_ hb nb
      (ba_small w out unit nj test (count_mul w ha ha four) (aq_live w four na na))
    · rintro n x y hn nn orig (⟨_,yo⟩|⟨avoid,ny⟩)
      · exact .inl yo
      have keep : BSpAvoid Q e o t n :=
        fun p hp pn pt => avoid p hp pn (cd_trans w pt ⟨d,hd,td⟩)
      exact .inr (src.2.2 n n y x hn nn am_refl (.inr ⟨keep,ny⟩) orig)
    rintro n x hn nn ne bn (⟨_,xo⟩|⟨avoid,_⟩)
    · exact xo
    obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
    have pd := cd_trans w pn (cover n hn nn bn)
    exact (avoid p hp pn (cd_trans w pd ⟨t,ht,aq_comm w td (cd_axis w hd)⟩)).elim
  have hq := rc_succ (count_one w) pair
  have nq := ri_two_live w pair
  obtain ⟨m,hm,four⟩ := cd_mul w hq hq
  exact ⟨blocks,bsp_tail_unbounded w src hm (aq_live w four nq nq) (blocks q m pair four)⟩

#print axioms bsp_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
