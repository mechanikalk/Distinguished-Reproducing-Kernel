import BRcDelta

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

/-- The second allowance covers s times the earlier constant since
    d is positive and s is its successor. -/
theorem brc_twice (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (hr : rc_count Q e o r) (sk : am_mul Q e o s k j)
    (dr : am_mul Q e o d r l) (ll : IntrinsicSum Q l l a)
    (hn : rc_count Q e o n) (box : BEBox Q e o k r n x) :
    BEBox Q e o j a n x := by
  obtain ⟨v,_,sr⟩ := cd_mul w (rc_succ hd ds) hr
  have rl := be_mono w hr (be_pos w hd nd) (am_one_right w (cd_axis w hr))
    (aq_comm w dr (cd_axis w hr))
  exact be_more w hn (bds_harmonic_add w (bo_inside w) rl
    (ad_right w (an_group w) ds dr am_one_left sr) ll)
    (be_extend w (rc_succ hd ds) sk sr box)

theorem brc_repeat (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (pu : am_mul Q e o p u v) (pv : am_mul Q e o p v b)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (sk : am_mul Q e o s k j) (dr : am_mul Q e o d r l)
    (hn : rc_count Q e o n)
    (more : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o b) (BUCoeff Q e o A B h)) i F)
    (earlier : ∀ G, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i G →
      ∀ m x, rc_count Q e o m → BENear Q e o p n m →
        BOTotal Q e o G m x → BEBox Q e o k r m x)
    (twice : IntrinsicSum Q r r g)
    (lower : ∀ H, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      ∀ q m x, am_mul Q e o p p q → rc_count Q e o m → BENear Q e o q n m →
        BOTotal Q e o H m x → BEBox Q e o k g m x)
    (read : BOTotal Q e o F n z) : BEBox Q e o j l n z := by
  rcases hs_row_cases w n o with no|nn
  · exact be_blank w (count_mul w (rc_succ hd ds) hk sk) (count_mul w hd hr dr) no read
  have data := bu_data w (bu_law w hA hB hh)
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨keep,rate⟩ := gap p hp pt
  obtain ⟨c,f₁,f₂,x,y,hc,box,ce,fe,sv,dp,save⟩ := rate a pa
  obtain ⟨G,H,left,right,rel⟩ := brc_walk w hA hB hh hp keep pa hu pu pv more
  have hv := count_mul w hp.1 hu pu
  have src := (bo_layer w (bfs_keep w data (bic_test w (count_mul w hp.1 hv pv))) more).2
  have mid := (bo_layer w (bfs_keep w data (bic_test w hv)) left).2
  have out := (bo_layer w (bfs_keep w data (bic_test w hu)) right).2
  exact brc_cost w mid out hp hd ds hc box ce fe sv dp save hk hr sk dr hn nn
    (earlier G left) twice (lower H right) ((bo_sum_data w (bo_sum_data w src)).2.1 n z hn nn read)
    (fun _ pp => brc_total (F:=F) w mid out hp.1 hp.2.1 (data.2.1 p a hp.1 hp.2.1 pa) rel pp hn read)

/-- For a fresh factor the two strides use the same preceding
    intersection. Only their interpolation endpoints are needed. -/
theorem brc_fresh (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p t)
    (fresh : ¬ CountDvd Q e o p u) (pu : am_mul Q e o p u v)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (sk : am_mul Q e o s k j) (dr : am_mul Q e o d r l)
    (hn : rc_count Q e o n)
    (more : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i H)
    (earlier : ∀ G, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i G →
      ∀ m x, rc_count Q e o m → BENear Q e o p n m →
        BOTotal Q e o G m x → BEBox Q e o k r m x)
    (other : ∀ G, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i G →
      ∀ q m x, am_mul Q e o p p q → rc_count Q e o m → BENear Q e o q n m →
        BOTotal Q e o G m x → BEBox Q e o k r m x)
    (read : BOTotal Q e o H n z) : BEBox Q e o j l n z := by
  rcases hs_row_cases w n o with no|nn
  · exact be_blank w (count_mul w (rc_succ hd ds) hk sk) (count_mul w hd hr dr) no read
  have data := bu_data w (bu_law w hA hB hh)
  have hi := (bo_layer w (bfs_keep w data (bic_test w (count_mul w hp.1 hu pu))) more).1
  obtain ⟨G,orig⟩ := bo_supply (F:=BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) hi
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨keep,rate⟩ := gap p hp pt
  obtain ⟨c,b,v₁,x,y,hc,box,ce,be,sb,dp,save⟩ := rate a pa
  obtain ⟨I,left,right,rel,add⟩ := bic_layer w hA hB hh hu hp fresh keep pu pa orig more
  obtain ⟨X',total⟩ := (bo_sum_data w (bo_sum_data w left)).1 n hn nn
  obtain ⟨Y',cut⟩ := (bo_sum_data w (bo_sum_data w right)).1 n hn nn
  have src := (bo_layer w (bfs_keep w data (bic_test w (count_mul w hp.1 hu pu))) more).2
  obtain ⟨m,twice⟩ := (an_group w).reversible.toProbeSum.total r r
  refine brc_cost w left left hp hd ds hc box ce be sb dp save hk hr sk dr hn nn
    (earlier G orig) twice ?_
    ((bo_sum_data w (bo_sum_data w src)).2.1 n z hn nn read) ?_
  · intro q m' u' pp hm near read
    exact be_more w hm ⟨r,hr,twice⟩ (other G orig q m' u' pp hm near read)
  intro q pp
  exact bsx_change w left right hp (data.2.1 p a hp.1 hp.2.1 pa) rel pp hn nn total cut
    (add n X' Y' z hn total cut read)

#print axioms brc_twice
#print axioms brc_repeat
#print axioms brc_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
