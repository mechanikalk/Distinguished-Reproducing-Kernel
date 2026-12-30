import BZbBand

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
variable {F G : X → X → Prop}

/-- Use the bound at every smaller endpoint to pay for the restored
    column. Its one signed difference supplies both estimates at n. -/
theorem bzb_restore (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (hu : rc_count Q e o u)
    (cost : ∀ k n x t, rc_count Q e o k → rc_count Q e o n → ¬ SameRow Q n o →
      (∀ i y, rc_count Q e o i → Smaller Q e o i n →
        BOTotal Q e o F i y → BEBox Q e o k u i y) →
      BOTotal Q e o F n x → BOTotal Q e o G n t →
        ∃ y, IntrinsicSum Q t y x ∧ BEBox Q e o k e n y) :
    BZbStep Q e o u F G := by
  intro k r s d j b hk hr hd rs dj su band n z hn nn orig
  refine row_count_descent w (fun i => ∀ x, ¬ SameRow Q i o → BOTotal Q e o F i x →
    BEBox Q e o k s i x ∧ (Within Q e o b i → BEBox Q e o k j i x)) ?_ hn z nn orig
  intro i hi ih x ni read
  have earlier : ∀ l y, rc_count Q e o l → Smaller Q e o l i →
      BOTotal Q e o F l y → BEBox Q e o k u l y := by
    intro l y hl li got
    rcases hs_row_cases w l o with lo|nl
    · exact be_blank w hk hu lo got
    exact be_more w hl su (ih l hl li y nl got).1
  obtain ⟨t,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 i hi ni
  obtain ⟨y,ty,small⟩ := cost k i x t hk hi ni earlier read obs
  obtain ⟨all,late⟩ := band i t hi ni obs
  exact ⟨be_add w hk hr (count_one w) all small ty rs,
    fun bi => be_add w hk hd (count_one w) (late bi) small ty dj⟩

theorem bzb_filter (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (rel : BEFilter Q e o p a F G)
    (hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v)
    (hu : rc_count Q e o u) (uv : am_mul Q e o u v x) (save : Within Q e o x p) :
    BZbStep Q e o u F G := by
  refine bzb_restore w out hu ?_
  intro k n z t hk hn nn earlier orig obs
  obtain ⟨y,ty⟩ := (an_group w).reversible.onto t z
  exact ⟨y,ty,byz_shift w data out hp ha rel hc box ce hu uv save hk hn nn earlier orig obs ty⟩

theorem bzb_diff (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (rel : BSpDiff Q e o p F G)
    (hu : rc_count Q e o u) (up : Within Q e o u p) : BZbStep Q e o u F G := by
  refine bzb_restore w out hu ?_
  intro k n z t hk hn nn earlier orig obs
  have stride := bk_stride w data hp.1 hp.2.1
  obtain ⟨y,first⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
  obtain ⟨_,_,pk⟩ := cd_mul w hp.1 hk
  have old := be_stride w data hp.1 hp.2.1 hk hu pk hn nn
    (fun i a hi near => earlier i a hi (be_earlier w hp.1 hp.2.1 hp.2.2.1 nn hi near)) first
  exact ⟨y,bsp_diff_total w data out hp rel orig first obs,
    be_reduce w hp.1 hp.2.1 hk (count_one w) hn (bo_signed w (bo_sum_data w stride) first)
      pk (am_one_right w (cd_axis w hp.1)) (be_more w hn up old)⟩

#print axioms bzb_restore
#print axioms bzb_filter
#print axioms bzb_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
