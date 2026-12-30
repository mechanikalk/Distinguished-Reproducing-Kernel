import BSzJump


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

/-- A constant, even on the entire next stopped set, has a negligible
    double total. In particular this applies to the square offset. -/
theorem bsz_offset (w : rw_marked Q e o f M D P)
    (stack : BInStack Q e o (BAOnes Q e) s W) (hd : rc_count Q e o d) :
    BOThin Q e o (BSzKeep Q e o (BInPass Q e o W) (fun _ x => SameRow Q x d)) := by
  obtain ⟨j,sj⟩ := (an_group w).reversible.toProbeSum.total s e
  have next := bin_more stack sj
  have data := (bin_layer w (ba_ones w) next).2
  have constant : BOData Q e o (fun _ y => SameRow Q y d) :=
    ⟨fun _ _ _ => ⟨d,am_refl⟩,fun _ _ _ _ yd => .inl (count_move w hd (am_rev yd)),
      fun _ _ _ _ _ _ _ xd yd => am_trans xd (am_rev yd)⟩
  refine bsz_flat_thin w (bsz_keep w data constant) ?_ (bsz_weight w next constant hd ?_)
  · rintro n x _ _ (⟨_,xd⟩|⟨_,xo⟩)
    · exact count_move w hd (am_rev xd)
    exact rc_null xo
  exact fun _ _ _ _ _ xd => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xd⟩

/-- A fresh prime takes a pure power into the next stopped set. The
    earlier escape test certifies that it was outside the previous one. -/
theorem bsz_next (w : rw_marked Q e o f M D P)
    (stack : BInStack Q e o (BAOnes Q e) s W)
    (hq : CountPrime Q e o q) (pow : rpow_at Q e o q s t)
    (hp : CountPrime Q e o p) (diff : ¬ SameRow Q q p) (pt : am_mul Q e o p t m) :
    BSzStop Q e o (BInPass Q e o W) m := by
  obtain ⟨hs,data⟩ := bin_layer w (ba_ones w) stack
  obtain ⟨j,sj⟩ := (an_group w).reversible.toProbeSum.total s e
  obtain ⟨r,sr,last⟩ := bin_powers w (ba_ones w) am_refl hq stack
  have rt := rpow_unique w sr pow
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w hq sr q).1 am_refl)
  have pr := am_move w pt am_refl (am_rev rt) am_refl
  have miss : ¬ CountDvd Q e o p r := fun dvd =>
    (multiplicity_support w hp ((multiplicity_power w hq sr p).2 diff)).mp dvd am_refl
  have first : BORepeat Q e o (BAOnes Q e) o (BAOnes Q e) := bo_begin am_refl
  have top := bin_insert w (ba_ones w) (bsz_div_factor w first) stack sj hp hr miss pr last
    (am_one_right w (cd_axis w (rc_succ hs sj)))
  obtain ⟨v,mv⟩ := (bin_data w (bin_data w data)).1 m (count_mul w hp.1 hr pr)
    (aq_live w pr hp.2.1 nr)
  exact ⟨v,mv,top.2 o _ (bin_begin am_refl) v mv⟩

#print axioms bsz_offset
#print axioms bsz_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
