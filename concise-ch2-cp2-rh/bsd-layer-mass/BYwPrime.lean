import BYvModel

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Keep distinct bounds for the two prime powers. The prime reading
    itself sets one of the two factors bounding the mixed term. -/
theorem byw_prime_cost (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p d) (ii : am_mul Q e o i i a)
    (px : BSmSize Q e o G p x) (dy : BSmSize Q e o G d y)
    (xr : Within Q e o x r) (ri : IntrinsicSum Q r i α)
    (mul : am_mul Q e o α x β) (add : IntrinsicSum Q β a γ)
    (last : IntrinsicSum Q γ y δ) : Within Q e o p δ := by
  have src := bu_reading w hA hB mask
  obtain ⟨hi,data⟩ := bo_layer w src.1 path
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have one := bk_unit w unit path
  obtain ⟨_,⟨q,_,hq,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨l,hl,qq⟩ := cd_mul w hq.1 hq.1
  obtain ⟨g,pg⟩ := src.1.1 p hp.1 hp.2.1
  obtain ⟨b,qb⟩ := src.1.1 q hq.1 hq.2.1
  obtain ⟨u,qu⟩ := data.1 q hq.1 hq.2.1
  obtain ⟨z,lz⟩ := data.1 l hl (aq_live w qq hq.2.1 hq.2.1)
  have bo := (src.2.1 q hq).2 cut q b (cd_self w hq.1) qb
  have iu := (rc_add_zero w bo).mp (an_swap w (bo_prime w src.1 unit path hq qb qu))
  obtain ⟨_,hz,_,_,iv,s,hs,zs⟩ :=
    bpy_column w hA hB mask hq cut path (rpow_one w (cd_axis w hq.1)) qq qu lz
  have za := (ag_rows w am_refl am_refl (am_congr w iv ii am_refl (am_rev iu))).mp zs
  obtain ⟨hx,X',pX,sx⟩ := px
  obtain ⟨hy,Y',dY,sy⟩ := dy
  obtain ⟨t,m,n,pe,go,yt,zn⟩ := bpy_full w hA hB mask hp keep pg hq cut pp qq path
    (rpow_zero (cd_axis w hp.1)) (rpow_zero (cd_axis w hq.1))
    (am_one_right w (cd_axis w (count_mul w hp.1 hp.1 pp)))
    (am_one_right w (cd_axis w hl)) (am_one_right w (cd_axis w hp.1)) one pX dY lz
  have tp := am_congr w pe (am_one_right w (cd_axis w hp.1)) am_refl am_refl
  have bx : Box Q e o X' x := ⟨x,hx,bo_inside w,sx⟩
  have by' : Box Q e o Y' y := ⟨y,hy,bo_inside w,sy⟩
  have bg := bq_box_diff w (be_extent w xr bx) (be_self w hi)
    (bo_prime w src.1 unit path hp pg pX) ri
  have bz : Box Q e o z a := ⟨z,hz,⟨s,hs,za⟩,.inl am_refl⟩
  have bn := be_plus w bz (bq_box_mul w bg bx go mul) zn (an_swap w add)
  exact bk_upper w (bo_box w tp (bq_box_diff w bn by' (an_swap w yt) last))

/-- With r the greatest count whose square fits in p, the two
    contributions r |G(p)| and |G(p²)| cover p up to (i² + i + 1)r. -/
theorem byw_prime (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p d) (root : BWnRoot Q e o p r)
    (px : BSmSize Q e o G p x) (dy : BSmSize Q e o G d y)
    (ii : am_mul Q e o i i a) (ai : IntrinsicSum Q a i b)
    (be : IntrinsicSum Q b e k) (kr : am_mul Q e o k r c)
    (rx : am_mul Q e o r x u) (uy : IntrinsicSum Q u y v)
    (vc : IntrinsicSum Q v c z) : Within Q e o p z := by
  have hi := (bo_layer w (bu_reading w hA hB mask).1 path).1
  have ha := count_mul w hi hi ii
  have hb := count_add w ha hi ai
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,hs,br⟩ := cd_mul w hb root.1
  have sr := ad_right w (an_group w) be br am_one_left kr
  rcases bds_bound w (.inl px.1) root.1 with lt|xr
  · obtain ⟨j,rj⟩ := plus r e
    have hj := rc_succ root.1 rj
    obtain ⟨l,hl,jj⟩ := cd_mul w hj hj
    have pl := (bds_bound w (.inl hl) hp.1).resolve_right (fun lp =>
      read_no_back w ⟨e,count_one w,am_one_live w,rj⟩ (root.2.2 j l hj jj lp))
    obtain ⟨t,_,rt⟩ := cd_mul w root.1 hj
    obtain ⟨m,tr⟩ := plus t r
    obtain ⟨n,pn⟩ := plus p e
    have ml := defect_assoc w tr rj (ad_right w (an_group w) rj rt am_one_left jj)
    have pm := bmo_loss_cancel w pn ml (bcv_less w pl pn)
    exact within_trans w pm (bds_harmonic_add w
      (within_trans w (be_mono w root.1 (bcv_less w lt rj) rt rx) ⟨y,dy.1,uy⟩)
      ⟨s,hs,an_swap w sr⟩ tr vc)
  obtain ⟨α,ri⟩ := plus r i
  obtain ⟨β,_,mul⟩ := cd_mul w (count_add w root.1 hi ri) px.1
  obtain ⟨γ,add⟩ := plus β a
  obtain ⟨δ,last⟩ := plus γ y
  have bound := byw_prime_cost w hA hB mask path hp keep pp ii px dy xr ri mul add last
  obtain ⟨l,_,ix⟩ := cd_mul w hi px.1
  obtain ⟨m,al⟩ := plus a l
  have um := az_rotate w (ad_right w (an_group w) ri rx ix mul) (an_swap w al) add
  obtain ⟨t,_,ar⟩ := cd_mul w ha root.1
  obtain ⟨n,_,ir⟩ := cd_mul w hi root.1
  have er := root.2.2 e e (count_one w) am_one_left (be_pos w hp.1 hp.2.1)
  have ms := bds_harmonic_add w (be_mono w ha er (am_one_right w (cd_axis w ha)) ar)
    (be_mono w hi xr ix ir) al (ad_right w (an_group w) ai ar ir br)
  exact within_trans w bound (bds_harmonic_add w (bo_inside w)
    (within_trans w ms ⟨r,root.1,sr⟩) (bp_swap w um last uy) vc)

#print axioms byw_prime_cost
#print axioms byw_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
