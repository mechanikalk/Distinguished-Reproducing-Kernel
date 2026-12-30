import BGeRows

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

/-- With no supported prime only the unit survives. It contributes
    once in the divisor scan of every positive row. -/
theorem bge_unit_value (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (te : SameRow Q t e)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BODiv Q e o (BFsKeep Q o (BFsInside Q e o t) F) n x) : SameRow Q x e := by
  have keep := bsz_keep w (ba_ones w) (ba_ones w)
  refine bo_forward (F:=BFsKeep Q o (BFsInside Q e o t) F) w keep ?_ read (bex_unit_scan w hn hn nn)
  intro i u v hi ni iu iv
  rcases hs_row_cases w i e with ie|other
  · have inside : BFsInside Q e o t i := fun _ _ hit =>
      cd_move w hit am_refl (am_trans ie (am_rev te))
    have fu := (iu.resolve_right (fun no => no.1 inside)).2
    have start : BSzKeep Q e o (BAOnes Q e) (BAOnes Q e) e e :=
      .inl ⟨⟨o,⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,
        bo_start am_refl am_refl⟩,am_refl⟩,am_refl⟩
    exact am_trans (data.2.2 i e u e hi ni ie fu one)
      (am_rev (keep.2.2 i e v e hi ni ie iv start))
  obtain ⟨p,hp,pi⟩ := count_prime_factor w hi ni other
  have outside : ¬ BFsInside Q e o t i := by
    intro support
    obtain ⟨_,hr,pr⟩ := cd_move w (support p hp pi) am_refl te
    exact hp.2.2.1 (factor_one w hp.1 hr pr).1
  have uo := (iu.resolve_left (fun yes => outside yes.1)).2
  have vo := (iv.resolve_left (fun yes => other (bsz_first w hi ni yes.1))).2
  exact am_trans uo (am_rev vo)

theorem bge_unit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (ht : rc_count Q e o t) (te : SameRow Q t e) :
    BGeRate Q e o e e (BODiv Q e o (BFsKeep Q o (BFsInside Q e o t) F)) := by
  have kept := bfs_keep w data (bfs_inside w ht)
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨R,out,mul⟩ := bge_mul w kept ho
  refine ⟨R,out,brv_scale w kept out ho mul (bfs_unit w data one te),?_⟩
  intro n x y z hn nn nx ny ex
  obtain ⟨u,nu⟩ := kept.1 n hn nn
  have yo := (am_zero w (mul n u y hn nn nu ny)).mpr (.inl am_refl)
  have xe := bge_unit_value w data one te hn nn nx
  exact an_swap w ((rc_add_zero w yo).mpr (am_trans (am_rev xe)
    (am_congr w am_one_left ex am_refl am_refl)))

/-- A thin row with the same fixed difference at every index has
    zero difference. Otherwise the divisor scan of the unit would fade. -/
theorem bge_constant (w : rw_marked Q e o f M D P)
    (out : BOData Q e o H) (thin : BOThin Q e o H)
    (hx : Whole Q e o x) (hy : Whole Q e o y)
    (diff : ∀ n v, rc_count Q e o n → ¬ SameRow Q n o → H n v → IntrinsicSum Q v x y) :
    SameRow Q x y := by
  have grp := an_group w
  obtain ⟨z,xz⟩ := grp.reversible.onto x y
  rcases hs_row_cases w z o with zo|nz
  · exact (rc_add_zero w zo).mp xz
  have hz := bpo_diff w hy hx (an_swap w xz)
  have he := count_one w
  have src := bo_repeat_data w (bfs_keep w (ba_ones w) (bfs_inside w he))
  have pass : BOThin Q e o (BODiv Q e o (BFsKeep Q o (BFsInside Q e o e) (BAOnes Q e))) := by
    refine (bsl_scale w src out hz nz ?_).mp thin
    intro n u v hn nn nu nv
    have ue := bge_unit_value w (ba_ones w) am_refl am_refl hn nn nu
    have zv := grp.cancel xz (an_swap w (diff n v hn nn nv)) am_refl
    exact am_move w (am_one_right w (am_star_axis w (whole_real w hz))) am_refl (am_rev ue) zv
  have step := (grp.reversible.toProbeSum.zero (ra_origin w) e).1
  exact (am_one_live w ((bfs_zero w (ba_ones w) am_refl (t:=e) am_refl e).mp
    ⟨_,bo_more (bo_begin am_refl) step,pass⟩)).elim

/-- Scale both residuals on the very same input. Their difference
    is the constant bc − ad, so thinness forces the cross products to agree. -/
theorem bge_rigid (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (data : BOData Q e o F) (first : BGeRate Q e o a b F) (second : BGeRate Q e o c d F)
    (ad : am_mul Q e o a d x) (bc : am_mul Q e o b c y) : SameRow Q x y := by
  obtain ⟨R,src,rt,left⟩ := first
  obtain ⟨S,dst,st,right⟩ := second
  obtain ⟨U,hU,dr⟩ := bge_mul w src (show Whole Q e o d from .inl hd)
  obtain ⟨V,hV,bs⟩ := bge_mul w dst (show Whole Q e o b from .inl hb)
  obtain ⟨H,out,sub⟩ := bge_sub w hU hV
  have tv := brv_scale w dst hV (.inl hb) bs st
  have th := (bin_thin w hV out hU (fun n v h u hn nn nv nh nu =>
    an_swap w (sub n h v u hn nn nh nv nu)) tv).mpr (brv_scale w src hU (.inl hd) dr rt)
  refine bge_constant w out th (.inl (count_mul w ha hd ad)) (.inl (count_mul w hb hc bc)) ?_
  intro n h hn nn nh
  obtain ⟨u,nu⟩ := hU.1 n hn nn
  obtain ⟨v,nv⟩ := hV.1 n hn nn
  obtain ⟨r,nr⟩ := src.1 n hn nn
  obtain ⟨s,ns⟩ := dst.1 n hn nn
  obtain ⟨z,nz⟩ := data.1 n hn nn
  obtain ⟨i,bz,_⟩ := am_total w (cd_axis w hb) z
  obtain ⟨j,dz,_⟩ := am_total w (cd_axis w hd) z
  obtain ⟨k,di,_⟩ := am_total w (cd_axis w hd) i
  have ux := ag_distrib w (left n z r i hn nn nz nr bz) (dr n r u hn nn nr nu)
    (aq_comm w ad (cd_axis w hd)) di
  have vy := ag_distrib w (right n z s j hn nn nz ns dz) (bs n s v hn nn ns nv)
    bc (packet_commute w dz bz di)
  obtain ⟨g,hx⟩ := (an_group w).reversible.toProbeSum.total h x
  have vg := az_rotate w (an_swap w (sub n h v u hn nn nh nv nu)) hx ux
  exact (ag_rows w am_refl am_refl ((an_group w).cancel vg vy am_refl)).mp hx

#print axioms bge_unit_value
#print axioms bge_unit
#print axioms bge_constant
#print axioms bge_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
