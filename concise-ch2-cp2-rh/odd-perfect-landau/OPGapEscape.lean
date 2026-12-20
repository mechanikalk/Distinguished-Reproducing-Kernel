import OPGapMultiple

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- All bounded divisor tests and both bounded gap tests can miss
    together. The larger input still has a generated obstruction. -/
theorem op_gap_escape (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (six : IntrinsicSum Q t t i) (hm : rc_count Q e o m) :
    ∃ l r y b n, rc_count Q e o l ∧ am_mul Q e o l l r ∧ am_mul Q e o i r y ∧
      rc_count Q e o y ∧ Smaller Q e o m y ∧ CountEven Q e o y ∧
      am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧ (¬ CountCover Q e o n) ∧
      OPGapHit Q e o y (OPGapGenerated Q e o) ∧
      (∀ p, rc_count Q e o p → Within Q e o p m → CountDvd Q e o p n → SameRow Q p e) ∧
      ∀ u v k a, rc_count Q e o u → (¬ SameRow Q u o) → rc_count Q e o v →
        (¬ SameRow Q v o) → rc_count Q e o k → IntrinsicSum Q k u a →
        IntrinsicSum Q a v y → OPGapState Q e o u v k →
        Smaller Q e o m u ∧ Smaller Q e o m v := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hi := count_add w ht ht six
  have ni := aq_live w ((ri_double w two).mpr six) (roc_live w one two) (roc_live w hd three)
  obtain ⟨s,hs,mm⟩ := cd_mul w hm hm
  obtain ⟨z,se⟩ := plus s e
  have hz := rc_succ hs se
  obtain ⟨j,hj,nj,through⟩ := count_common_multiple w hz
  obtain ⟨l,r,y,b,n,hl,nl,jl,ll,ir,hy,ny,yy,be,blocked⟩ := op_gap_multiple w hi ni hj nj
  have hr := count_mul w hl hl ll
  have all (p : X) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
      (ps : Within Q e o p s) : CountDvd Q e o p l :=
    cd_trans w (through p hp np (within_trans w ps ⟨e,one,se⟩)) jl
  have ly : CountDvd Q e o l y := cd_trans w (show CountDvd Q e o l r from ⟨l,hl,ll⟩)
    ⟨i,hi,aq_comm w ir (cd_axis w hr)⟩
  have zl := cd_trans w (through z hz (roc_live w hs se)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩) jl
  have zy := divisor_within w hz ny (cd_trans w zl ly)
  have ms := count_square_bound w hm mm
  have my := (op_bound w hy hm).resolve_left (fun ym =>
    read_no_back w (show Smaller Q e o s z from ⟨e,one,am_one_live w,se⟩)
      (within_trans w zy (within_trans w ym ms)))
  obtain ⟨g,hg,tg⟩ := cd_mul w ht hr
  have gg := ad_right w (an_group w) six tg tg ir
  have dy : CountDvd Q e o d y := ⟨g,hg,(ri_double w two).mpr gg⟩
  obtain ⟨u,v,k,a,hu,nu,hv,nv,hk,nk,ku,av,rel⟩ :=
    (op_gap_choice w two hy ny dy yy be).resolve_left blocked
  refine ⟨l,r,y,b,n,hl,ll,ir,hy,my,⟨g,hg,gg⟩,yy,be,blocked,
    ⟨u,v,k,a,hu,nu,hv,nv,hk,nk,ku,av,(op_gap_generation w two hu hv hk).mp rel⟩,?_,?_⟩
  · intro p hp pm pn
    have np : ¬ SameRow Q p o := by
      obtain ⟨_,_,prod⟩ := pn
      exact fun po => roc_live w (count_mul w hy hy yy) be ((am_zero w prod).mpr (.inl po))
    have py := cd_trans w (all p hp np (within_trans w pm ms)) ly
    obtain ⟨q,hq,pq⟩ := cd_diff w hp one (cd_trans w py ⟨y,hy,yy⟩) pn be
    exact (factor_one w hp hq pq).1
  intro p q c x hp np hq nq hc cp xq state
  obtain ⟨f',cf⟩ := plus c q
  have fp := bezout_translate w cp (an_swap w cf) (an_swap w xq)
  exact ⟨op_gap_above w two three six hl nl ll ir hm mm all hp np hq hc cp xq state,
    op_gap_above w two three six hl nl ll ir hm mm all hq nq hp hc cf fp (op_gap_swap w hq state)⟩

#print axioms op_gap_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
