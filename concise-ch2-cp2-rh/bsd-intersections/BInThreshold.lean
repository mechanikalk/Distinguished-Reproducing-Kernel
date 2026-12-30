import BInFirst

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

/-- A unit row starts at one. Each extra difference doubles the
    first index. Both running sums retain the same first entry. -/
theorem bin_threshold (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (data : BOData Q e o F) (unit : F e e)
    (path : BInStack Q e o F i G) (pow : rpow_at Q e o n i r) :
    BInFirst Q e o G r ∧ BInFirst Q e o (BOTotal Q e o G) r := by
  have generated : BOData Q e o G ∧ ∃ d, rpow_at Q e o n i d ∧ BInFirst Q e o G d := by
    refine path (fun j H => BOData Q e o H ∧
      ∃ d, rpow_at Q e o n j d ∧ BInFirst Q e o H d) ?_ ?_
    · intro j jo
      refine ⟨data,e,(rpow_zero_iff w (cd_axis w prime.1) jo).mpr am_refl,?_,
        fun u hit => data.2.2 e e u e (count_one w) (am_one_live w) am_refl hit unit⟩
      intro d u hd nd de _
      obtain ⟨a,ha,ad⟩ := (rc_cases hd).resolve_left nd
      exact (read_no_back w de ⟨a,ha,an_swap w ad⟩).elim
    rintro j k H ⟨old,d,jd,first⟩ jk
    obtain ⟨hd,_⟩ := tally_input w ((multiplicity_power w prime jd n).1 am_refl)
    obtain ⟨t,_,dt⟩ := cd_mul w prime.1 hd
    exact ⟨bin_data w old,t,rpow_succ jd jk dt,bin_double w old two prime jd dt first⟩
  obtain ⟨src,d,pd,first⟩ := generated
  have dr := rpow_unique w pd pow
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  have atR : BInFirst Q e o G r := by
    constructor
    · rintro x u hx nx ⟨a,ha,na,xa⟩ hit
      exact first.1 x u hx nx ⟨a,ha,na,(ag_rows w am_refl am_refl (am_rev dr)).mp xa⟩ hit
    intro u hit
    obtain ⟨v,read⟩ := src.1 d (count_move w hr (am_rev dr)) (fun eq => nr (am_trans (am_rev dr) eq))
    exact am_trans (src.2.2 r d u v hr nr (am_rev dr) hit read) (first.2 v read)
  exact ⟨atR,bin_prefix w hr nr (bin_prefix w hr nr atR)⟩

#print axioms bin_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
