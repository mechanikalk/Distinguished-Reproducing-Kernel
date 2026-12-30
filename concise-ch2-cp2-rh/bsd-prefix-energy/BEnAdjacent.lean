import BEnRead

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

/-- Compare the sum of squared signed prefixes with the endpoint times
    the magnitude prefix, using the same clearing count in both readings. -/
def BEnAdjacent (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ n l v h g x y z,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
      BEnRead Q e o G n l v h g → am_mul Q e o k g x →
      am_mul Q e o l n y → am_mul Q e o y v z → Within Q e o x z

/-- For the finitely many early indices the same clearing count multiplies
    a fixed bound. The signed average controls all subsequent indices.
    Apply both bounds before taking the square of each signed prefix. -/
theorem ben_adjacent (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (avg : BCnAverage Q e o G) : BEnAdjacent Q e o G := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,two⟩ := plus e e
  have he := count_one w
  have ht := rc_succ he two
  have nt := ri_two_live w two
  obtain ⟨b,kk⟩ := plus k k
  have hb := count_add w hk hk kk
  have tk := (ri_double w two).mpr kk
  have nb := aq_live w tk nt nk
  obtain ⟨s,hs,bb⟩ := cd_mul w hb hb
  obtain ⟨d,hd,late⟩ := avg s hs (aq_live w bb nb nb)
  obtain ⟨c,hc,early⟩ := bpz_early w data hs hd
  refine ⟨c,hc,?_⟩
  intro n l v h g x y z hn _nn cn hl nl cover read kg ln yv
  have hy := count_mul w hl hn ln
  have cap : ∀ i a u, rc_count Q e o i → Within Q e o i n →
      BOTotal Q e o (BSpSlice Q e o G l) i a →
      am_mul Q e o s a u → Box Q e o u y := by
    intro i a u hi small total sa
    have covered : BACovers Q e o i l :=
      fun j hj nj ji => cover j hj nj (within_trans w ji small)
    rcases bds_bound w (.inl hi) hd with di|id'
    · have ni : ¬ SameRow Q i o := fun io =>
        read_no_back w di ⟨d,hd,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
      obtain ⟨r,hr,_,dr⟩ := di
      obtain ⟨j,_,li⟩ := cd_mul w hl hi
      exact be_extent w (be_mono w hl small li ln)
        (late i l a u j hi ni ⟨r,hr,dr⟩ hl nl covered total sa li)
    obtain ⟨p,scan,box⟩ := bpz_prefix w data hl hi covered total
    obtain ⟨q,sp,_⟩ := am_total w (cd_axis w hs) p
    obtain ⟨r,_,lc⟩ := cd_mul w hl hc
    exact be_extent w (within_trans w (early i l p q r id' hl scan sp lc)
      (be_mono w hl cn lc ln)) (bq_box_mul w (be_self w hs) box sa sp)
  obtain ⟨p,a,g',_,m,_,_,_,_,_,_,_,hg,_,_,ft,pv,eg,_,sa,mp,prod,sum,sg,up,_⟩ :=
    ben_run w hb he hy bb (am_one_right w (cd_axis w hb)) am_one_left
      (fun _ _ _ _ => ben_slice w) cap read.1
  have endBox := bq_box_mul w (cap n a m hn (bo_inside w) ft sa) pv mp yv
  obtain ⟨r,zz⟩ := plus z z
  have zm := (ag_rows w (am_congr w prod yv am_refl am_refl) am_refl am_refl).mp sum
  have paid := within_trans w up (bds_harmonic_add w (bo_inside w) (bk_upper w endBox) zm zz)
  have eq := ben_square_same w data read.2.2 eg
  have kg' := am_move w kg am_refl eq am_refl
  obtain ⟨j,_,bg⟩ := cd_mul w hb hg
  have lower := be_mono w hg (count_square_bound w hb bb)
    (aq_comm w bg (cd_axis w hg)) (aq_comm w sg (cd_axis w hg))
  have hv := (biv_seen w read.1 (fun _ _ _ _ _ entry => (ben_slice w entry).1)).1
  exact be_order w ht nt (count_mul w hk hg kg') (count_mul w hy hv yv)
    (bhc_assoc w tk kg' bg) ((ri_double w two).mpr zz) (within_trans w lower paid)

#print axioms BEnAdjacent
#print axioms ben_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
