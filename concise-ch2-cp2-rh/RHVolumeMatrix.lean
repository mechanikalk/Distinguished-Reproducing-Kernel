import RHLineBasis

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}


-- Adapted from SignedPole.lean 82–84.
theorem hp_wedge_unique (w : rw_marked Q e o f M D P)
    (h : hp_wedge Q e o A B C) (g : hp_wedge Q e o A B T) : hp_same Q C T :=
  ⟨hp_minor_unique w h.1 g.1,hp_minor_unique w h.2.1 g.2.1,hp_minor_unique w h.2.2 g.2.2⟩

-- Adapted from SignedCyclic.lean 18–78.
/-- A row can be renamed without changing the represented dot product. -/
theorem hp_dot_move (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (rs : SameRow Q r s) : hp_dot Q e o A B s := by
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := h
  exact ⟨i,j,k,t,ai,bj,ck,jk,(ag_rows w am_refl am_refl rs).mp it⟩

theorem hp_dot_axis (w : rw_marked Q e o f M D P)
    (hb : hp_axes Q e B) (h : hp_dot Q e o A B r) : Aligned Q e r := by
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := h
  exact an_sum_axis w (am_closed w ai hb.1)
    (an_sum_axis w (am_closed w bj hb.2.1) (am_closed w ck hb.2.2) jk) it

theorem hp_dot_unique (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (g : hp_dot Q e o A B s) : SameRow Q r s := by
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := h
  obtain ⟨_,_,_,_,ap,bq,cu,qu,pv⟩ := g
  have group := an_group w
  have tv := group.single ((ag_rows w (am_congr w bj bq am_refl am_refl)
    (am_congr w ck cu am_refl am_refl) am_refl).mp jk) qu
  exact group.single ((ag_rows w (am_congr w ai ap am_refl am_refl) tv am_refl).mp it) pv

theorem hp_dot_annul_right (w : rw_marked Q e o f M D P)
    (hb : hp_axes Q e B) (ab : hp_wedge Q e o A B C) : hp_dot Q e o B C o := by
  obtain ⟨_,i,j,k,t,ai,bj,ck,jk,_⟩ := hp_dot_total w hb C
  exact ⟨i,j,k,t,ai,bj,ck,jk,hp_second_dot w hb ab ai bj ck jk⟩

/-- Exchange the second and third entries by polarizing in the second slot. -/
theorem hp_exchange_right (w : rw_marked Q e o f M D P)
    (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (af : hp_wedge Q e o A F G)
    (bg : hp_dot Q e o B G s) (fc : hp_dot Q e o F C r) : IntrinsicSum Q r s o := by
  obtain ⟨U,bf⟩ := hp_add_total w B F
  obtain ⟨V,cg⟩ := hp_add_total w C G
  have hu : hp_axes Q e U := ⟨an_sum_axis w hb.1 hf.1 bf.1,
    an_sum_axis w hb.2.1 hf.2.1 bf.2.1,an_sum_axis w hb.2.2 hf.2.2 bf.2.2⟩
  have au : hp_wedge Q e o A U V :=
    ⟨hp_minor_right w ab.1 af.1 bf.2.1 bf.2.2 cg.1,
     hp_minor_right w ab.2.1 af.2.1 bf.2.2 bf.1 cg.2.1,
     hp_minor_right w ab.2.2 af.2.2 bf.1 bf.2.1 cg.2.2⟩
  have hv := hp_wedge_axes w hu au
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨t,sr⟩ := g.reversible.toProbeSum.total s r
  have bv := hp_dot_add w (hp_dot_annul_right w hb ab) bg cg (zero s).1
  have fv := hp_dot_add w fc (hp_dot_annul_right w hf af) cg (zero r).2
  have vu := hp_dot_add w (hp_dot_swap w hv bv) (hp_dot_swap w hv fv) bf sr
  have eq := hp_dot_unique w (hp_dot_swap w hu vu) (hp_dot_annul_right w hu au)
  exact an_swap w ((ag_rows w am_refl am_refl eq).mp sr)

/-- Two exchanges preserve the actual volume row, including zero. -/
theorem hp_cyclic (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (bf : hp_wedge Q e o B F G)
    (fc : hp_dot Q e o F C r) : hp_dot Q e o A G r := by
  obtain ⟨U,au⟩ := hp_total w ha F
  obtain ⟨_,bu⟩ := hp_dot_total w hb U
  obtain ⟨_,ag⟩ := hp_dot_total w ha G
  have first := hp_exchange_right w hb hf ab au bu fc
  have second := hp_exchange w ha hf hb au bf ag bu
  exact hp_dot_move w ag (an_unique w second (an_swap w first))

-- Adapted from SignedMatrix.lean 18–105.
/-- A matrix is given by its three columns. Each output entry is a
    contraction of the input with a row of that matrix. -/
def hp_mulVec (Q : X → X → Prop) (e o : X) (F G H A U : X × X × X) :=
  hp_dot Q e o A (F.1,G.1,H.1) U.1 ∧
  hp_dot Q e o A (F.2.1,G.2.1,H.2.1) U.2.1 ∧
  hp_dot Q e o A (F.2.2,G.2.2,H.2.2) U.2.2

/-- The determinant is H contracted with the alternating minors of F,G. -/
def hp_det (Q : X → X → Prop) (e o : X) (F G H : X × X × X) (d : X) :=
  hp_axes Q e F ∧ hp_axes Q e G ∧ hp_axes Q e H ∧
  ∃ C, hp_wedge Q e o F G C ∧ hp_dot Q e o H C d

theorem hp_det_total (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H) :
    ∃ d, hp_det Q e o F G H d := by
  obtain ⟨C,fg⟩ := hp_total w hf G
  obtain ⟨d,hc⟩ := hp_dot_total w hh C
  exact ⟨d,hf,hg,hh,C,fg,hc⟩

theorem hp_det_axis (w : rw_marked Q e o f M D P)
    (h : hp_det Q e o F G H d) : Aligned Q e d := by
  obtain ⟨_,hg,_,_,fg,hc⟩ := h
  exact hp_dot_axis w (hp_wedge_axes w hg fg) hc

theorem hp_vec_total (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (F G H : X × X × X) : ∃ U, hp_mulVec Q e o F G H A U := by
  obtain ⟨i,ai⟩ := hp_dot_total w ha (F.1,G.1,H.1)
  obtain ⟨j,aj⟩ := hp_dot_total w ha (F.2.1,G.2.1,H.2.1)
  obtain ⟨k,ak⟩ := hp_dot_total w ha (F.2.2,G.2.2,H.2.2)
  exact ⟨(i,j,k),ai,aj,ak⟩

theorem hp_vec_axes (w : rw_marked Q e o f M D P)
    (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H)
    (au : hp_mulVec Q e o F G H A U) : hp_axes Q e U :=
  ⟨hp_dot_axis w (B := (F.1,G.1,H.1)) ⟨hf.1,hg.1,hh.1⟩ au.1,
    hp_dot_axis w (B := (F.2.1,G.2.1,H.2.1)) ⟨hf.2.1,hg.2.1,hh.2.1⟩ au.2.1,
    hp_dot_axis w (B := (F.2.2,G.2.2,H.2.2)) ⟨hf.2.2,hg.2.2,hh.2.2⟩ au.2.2⟩

theorem hp_dot_scale (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (la : hp_smul Q e o l A U)
    (lr : am_mul Q e o l r s) : hp_dot Q e o U B s := by
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := h
  have rl := ad_axis w lr
  obtain ⟨u,li,_⟩ := am_total w rl i
  obtain ⟨v,lj,_⟩ := am_total w rl j
  obtain ⟨z,lk,_⟩ := am_total w rl k
  obtain ⟨p,lt,_⟩ := am_total w rl t
  exact ⟨u,v,z,p,am_compose w la.1 ai li,am_compose w la.2.1 bj lj,
    am_compose w la.2.2 ck lk,ag_distrib w jk lj lk lt,ag_distrib w it li lt lr⟩

theorem hp_dot_left_sum (w : rw_marked Q e o f M D P)
    (hc : hp_axes Q e C) (ac : hp_dot Q e o A C i) (bc : hp_dot Q e o B C j)
    (ab : hp_add Q A B U) (ij : IntrinsicSum Q i j k) : hp_dot Q e o U C k := by
  have left {T : X × X × X} {r : X} (h : hp_dot Q e o T C r) : hp_axes Q e T := by
    obtain ⟨_,_,_,_,ai,bj,ck,_⟩ := h
    exact ⟨ad_axis w ai,ad_axis w bj,ad_axis w ck⟩
  have ha := left ac
  have hb := left bc
  have hu : hp_axes Q e U := ⟨an_sum_axis w ha.1 hb.1 ab.1,
    an_sum_axis w ha.2.1 hb.2.1 ab.2.1,an_sum_axis w ha.2.2 hb.2.2 ab.2.2⟩
  exact hp_dot_swap w hu (hp_dot_add w (hp_dot_swap w hc ac) (hp_dot_swap w hc bc) ab ij)

/-- Contracting after a matrix action gives the three old column readings
    combined with the input coefficients. -/
theorem hp_contract (w : rw_marked Q e o f M D P)
    (hc : hp_axes Q e C) (au : hp_mulVec Q e o F G H A U)
    (fc : hp_dot Q e o F C i) (gc : hp_dot Q e o G C j) (hc' : hp_dot Q e o H C k)
    (abc : hp_dot Q e o A (i,j,k) r) : hp_dot Q e o U C r := by
  obtain ⟨⟨p,q,u,v,ap,bq,cu,qu,pv⟩,⟨p',q',u',v',ap',bq',cu',qu',pv'⟩,
    p'',q'',u'',v'',ap'',bq'',cu'',qu'',pv''⟩ := au
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := abc
  have af : hp_smul Q e o A.1 F (p,p',p'') := ⟨ap,ap',ap''⟩
  have bg : hp_smul Q e o A.2.1 G (q,q',q'') := ⟨bq,bq',bq''⟩
  have ch : hp_smul Q e o A.2.2 H (u,u',u'') := ⟨cu,cu',cu''⟩
  have tail : hp_add Q (q,q',q'') (u,u',u'') (v,v',v'') := ⟨qu,qu',qu''⟩
  have full : hp_add Q (p,p',p'') (v,v',v'') U := ⟨pv,pv',pv''⟩
  exact hp_dot_left_sum w hc (hp_dot_scale w fc af ai)
    (hp_dot_left_sum w hc (hp_dot_scale w gc bg bj) (hp_dot_scale w hc' ch ck) tail jk) full it

theorem hp_det_unique (w : rw_marked Q e o f M D P)
    (h : hp_det Q e o F G H i) (g : hp_det Q e o F G H j) : SameRow Q i j := by
  obtain ⟨_,_,_,C,fg,hc⟩ := h
  obtain ⟨_,_,_,W,uv,hw⟩ := g
  obtain ⟨a,b,c,t,ha,hb,hc',bc,sum⟩ := hc
  have eq := hp_wedge_unique w fg uv
  exact hp_dot_unique w (B := W) ⟨a,b,c,t,am_move w ha am_refl eq.1 am_refl,
    am_move w hb am_refl eq.2.1 am_refl,am_move w hc' am_refl eq.2.2 am_refl,bc,sum⟩ hw

#print axioms hp_wedge_unique
#print axioms hp_dot_move
#print axioms hp_dot_axis
#print axioms hp_dot_unique
#print axioms hp_dot_annul_right
#print axioms hp_exchange_right
#print axioms hp_cyclic
#print axioms hp_det_total
#print axioms hp_det_axis
#print axioms hp_vec_total
#print axioms hp_vec_axes
#print axioms hp_dot_scale
#print axioms hp_dot_left_sum
#print axioms hp_contract
#print axioms hp_det_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
