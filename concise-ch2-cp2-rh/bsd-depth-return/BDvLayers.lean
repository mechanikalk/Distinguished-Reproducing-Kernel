import BDvNegative
import BDvBack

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

/-- The two splits come from one terminal observation. At the
    earlier row the remaining path is longer by exactly j minus i. -/
theorem bdv_layers (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (left : BORepeat Q e o F i G) (right : BORepeat Q e o F j H)
    (row : BOData Q e o R) (add : BGeAdd Q e o G R H)
    (ij : Within Q e o i j) (jk : Within Q e o j k) (fade : BOFades Q e o F k) :
    BCrSmall Q e o R ∧ BExRecur Q e o R := by
  obtain ⟨a,ha,ia⟩ := ij
  obtain ⟨d,hd,jd⟩ := jk
  obtain ⟨l,ad⟩ := (an_group w).reversible.toProbeSum.total a d
  have il := az_rotate w ia ad jd
  exact bdv_back w (bo_layer w src left).2 row (bo_layer w src right).2 add
    ⟨a,ha,an_swap w ad⟩ ((bsp_split w src left (count_add w ha hd ad) il).mp fade)
    ((bsp_split w src right hd jd).mp fade)

/-- The difference between distinct layers has a live entry at every
    prime, even if its original coefficient is blank there. -/
theorem bdv_live (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e)
    (left : BORepeat Q e o F i G) (right : BORepeat Q e o F j H)
    (row : BOData Q e o R) (add : BGeAdd Q e o G R H)
    (ij : Smaller Q e o i j) (hp : CountPrime Q e o p) :
    ∃ x, R p x ∧ ¬ SameRow Q x o := by
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨u,pu⟩ := (bo_layer w src left).2.1 p hp.1 hp.2.1
  obtain ⟨v,pv⟩ := (bo_layer w src right).2.1 p hp.1 hp.2.1
  obtain ⟨x,px⟩ := row.1 p hp.1 hp.2.1
  refine ⟨x,px,?_⟩
  intro xo
  have uv := (rc_add_zero w xo).mp (add p u x v hp.1 hp.2.1 pu px pv)
  have same := (an_group w).cancel (bo_prime w src one left hp pa pu)
    (bo_prime w src one right hp pa pv) uv
  exact read_no_back w ij ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev same)⟩

/-- Two earlier totals must actually reverse order. This uses one
    later success only. The first layer may have depth zero. -/
theorem bdv_reverse (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e)
    (left : BORepeat Q e o F i G) (right : BORepeat Q e o F j H)
    (ij : Smaller Q e o i j) (jk : Smaller Q e o j k) (fade : BOFades Q e o F k) :
    ∃ n x y, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
      BOTotal Q e o G n x ∧ BOTotal Q e o H n y ∧ Smaller Q e o y x := by
  have data := (bo_layer w src left).2
  have out := (bo_layer w src right).2
  obtain ⟨R,row,sub⟩ := bge_sub w out data
  have add : BGeAdd Q e o G R H :=
    fun n x y z hn nn nx ny nz => an_swap w (sub n y x z hn nn ny nx nz)
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have hp : CountPrime Q e o p :=
    ⟨rc_succ (count_one w) two,ri_two_live w two,fun ne => am_one_live w (rc_injective w two oe ne),
      fun _ _ ha hb => factor_two w ha hb two⟩
  obtain ⟨v,pv,nv⟩ := bdv_live w src one left right row add ij hp
  obtain ⟨a,ha,_,ia⟩ := ij
  obtain ⟨d,hd,nd,jd⟩ := jk
  obtain ⟨l,hl,ld⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨I,ii⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨J',jj⟩ := (an_group w).reversible.toProbeSum.total j e
  have step := bdv_layers w src (bo_more left ii) (bo_more right jj) (bo_repeat_data w row)
    (bpg_div_add w data row out add) ⟨a,ha,bp_swap w ia jj ii⟩
    ⟨l,hl,defect_assoc w jj (an_swap w ld) jd⟩ fade
  obtain ⟨_,n,u,g,hn,nn,_,nu,hg,ng,ug⟩ := bdv_negative w row step.2 hp.1 hp.2.1 pv nv
  obtain ⟨x,nx⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨y,ny⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
  have xu := bpg_total_add w data row out add n x u y hn nx nu ny
  exact ⟨n,x,y,hn,nn,nx,ny,g,hg,ng,ro_back w xu ug⟩

#print axioms bdv_layers
#print axioms bdv_live
#print axioms bdv_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
