import SignedComplement

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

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

#print axioms hp_dot_move
#print axioms hp_dot_axis
#print axioms hp_dot_unique
#print axioms hp_dot_annul_right
#print axioms hp_exchange_right
#print axioms hp_cyclic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
