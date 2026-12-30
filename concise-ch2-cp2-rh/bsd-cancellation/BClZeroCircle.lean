import BClZeroPrime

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

/-- A nonzero second ordinate would give a root of minus one after
    clearing by the square of its inverse. -/
theorem bcl_ordinate (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (no : ¬ TurnRoot Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (yp : Smaller Q e o y p)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (ab : IntrinsicSum Q a b c) (pc : CountDvd Q e o p c) : SameRow Q y o := by
  rcases hs_row_cases w y o with yo|ny
  · exact yo
  have py : ¬ CountDvd Q e o p y := fun hit =>
    read_no_back w yp (divisor_within w hp.1 ny hit)
  obtain ⟨t,ht,v,yt,ve⟩ := count_inverse w hy hp.1 hp.2.1 (bam_coprime w hp py)
  obtain ⟨u,hu,xt⟩ := cd_mul w hx ht
  obtain ⟨r,hr,uu⟩ := cd_mul w hu hu
  have hv := count_mul w hy ht yt
  obtain ⟨s,_,vv⟩ := cd_mul w hv hv
  obtain ⟨m,hm,tt⟩ := cd_mul w ht ht
  have hc := count_add w (count_mul w hx hx xx) (count_mul w hy hy yy) ab
  obtain ⟨n,_,cm⟩ := cd_mul w hc hm
  have rs := ad_right w (an_group w) ab (aq_quad w xt xt xx tt uu) (aq_quad w yt yt yy tt vv) cm
  have se := residue_mul w hp.1 hp.2.1 ve ve vv am_one_left
  obtain ⟨l,re⟩ := (an_group w).reversible.toProbeSum.total r e
  have nl := residue_add_right w hp.1 hp.2.1 se hr (an_swap w rs) (an_swap w re)
  exact (no ⟨u,r,l,hu,uu,re,residue_dvd_transport w hp.1 nl
    (cd_trans w pc ⟨m,hm,cm⟩)⟩).elim

/-- In the reflected overlap at zero both ordinates are forced to
    zero. Every hit therefore has the same original grid index. -/
theorem bcl_circle (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (no : ¬ TurnRoot Q e o p)
    (sq : am_mul Q e o p p m) (read : CountRead Q e o (BCvRing Q e o o p) m d l) :
    Within Q e o d e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have op : Smaller Q e o o p := ⟨p,hp.1,hp.2.1,(zero p).1⟩
  obtain ⟨r,_,_,_,_,index⟩ :=
    (bq_grid w hp.1 hp.2.1 sq).2 o o (rc_null am_refl) (rc_null am_refl) op op
  have single : ∀ i, BQSeen Q e o (BCvRing Q e o o p) m i → SameRow Q r i := by
    rintro i ⟨hi,ni,im,x,y,cell,a,b,c,xx,yy,ab,hit⟩
    obtain ⟨hx,hy,xp,yp⟩ := bcv_limits w hp sq hi ni im cell
    have hc := count_add w (count_mul w hx hx xx) (count_mul w hy hy yy) ab
    have pc := bam_gap w hp hc (.inl am_refl) (bv_blank w hit)
    exact index i x y (am_rev (bcl_ordinate w hp no hy hx xp yy xx (an_swap w ab) pc))
      (am_rev (bcl_ordinate w hp no hx hy yp xx yy ab pc)) cell
  refine bcv_conic_pack (R:=fun _ z => SameRow Q o z) w (count_one w) read ?_ ?_
  · intro i _
    exact ⟨⟨o,rc_null am_refl,⟨e,count_one w,am_one_live w,(zero e).1⟩,am_refl⟩,
      fun _ _ ou ov => am_trans (am_rev ou) ov,fun _ _ ou uv => am_trans ou uv⟩
  exact fun i j _ hi hj _ _ => am_trans (am_rev (single i hi)) (single j hj)

#print axioms bcl_ordinate
#print axioms bcl_circle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
