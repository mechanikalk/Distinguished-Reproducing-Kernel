import BInLast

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

/-- A repeated prime gives a single order of insertion. The
    proper sum at the next power is the full sum at this one. -/
theorem bin_power_at (w : rw_marked Q e o f M D P) (src : BOData Q e o G)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p i m) (pm : am_mul Q e o p m n)
    (atM : ∀ v, G m v → SameRow Q v x)
    (next : ∀ v, BInPass Q e o G m v → SameRow Q v o)
    (hit : BInPass Q e o G n y) : SameRow Q y x := by
  obtain ⟨hm,nm⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have hn := count_mul w hp.1 hm pm
  have nn := aq_live w pm hp.2.1 nm
  obtain ⟨a,ma⟩ := (bo_repeat_data w src).1 m hm nm
  obtain ⟨b,nb⟩ := src.1 n hn nn
  obtain ⟨c,nc⟩ := (bo_repeat_data w src).1 n hn nn
  have ya := (an_group w).cancel (bin_add w src hn nn nb hit nc)
    (an_swap w (bv_power w src hp pow pm ma nb nc)) am_refl
  exact am_trans ya (bin_full w src hm nm atM next ma)

theorem bin_powers (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (hp : CountPrime Q e o p)
    (path : BInStack Q e o F i G) :
    ∃ m, rpow_at Q e o p i m ∧ BInLast Q e o G m e := by
  refine (path (fun j U => BOData Q e o U ∧
    ∃ m, rpow_at Q e o p j m ∧ BInLast Q e o U m e) ?_ ?_).2
  · intro j jo
    refine ⟨data,e,(rpow_zero_iff w (cd_axis w hp.1) jo).mpr am_refl,
      fun v ev => data.2.2 e e v e (count_one w) (am_one_live w) am_refl ev unit,?_⟩
    intro k H after v hit
    have src := (bin_layer w data after).2
    have zero : BInPass Q e o H e o := ⟨o,rc_null am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,bo_start am_refl am_refl⟩
    exact (bin_data w src).2.2 e e v o (count_one w) (am_one_live w) am_refl hit zero
  rintro j k U ⟨src,m,pow,last⟩ jk
  have hm := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  obtain ⟨n,_,pm⟩ := cd_mul w hp.1 hm
  refine ⟨bin_data w src,n,rpow_succ pow jk pm,
    fun _ => bin_power_at w src hp pow pm last.1 (last.2 o U (bin_begin am_refl)),?_⟩
  intro l H after v hit
  obtain ⟨⟨_,prev⟩,zero,next⟩ := bin_later w last after
  exact bin_power_at w (bin_layer w src prev).2 hp pow pm zero next hit

#print axioms bin_power_at
#print axioms bin_powers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
