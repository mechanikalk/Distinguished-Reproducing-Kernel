import BCvBase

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

/-- A uniform saving leaves any prescribed finite amount of room at
    the prime itself. The single exceptional count covers both the
    original exceptions and every prime at most (d+1)(i+1). -/
theorem bcv_room (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (save : BVOutside Q e o (fun p => ∀ n x z l, rc_count Q e o n → ¬ SameRow Q n o →
      CountDvd Q e o p n → F n x → am_mul Q e o s x z → am_mul Q e o d n l →
      Box Q e o z l)) (hi : rc_count Q e o i) :
    BVOutside Q e o (fun p => ∃ b r, rc_count Q e o b ∧ IntrinsicSum Q b e r ∧
      IntrinsicSum Q r i p ∧ ∀ a, F p a → Box Q e o a b) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hs := rc_succ hd ds
  have ns := roc_live w hd ds
  obtain ⟨j,ej⟩ := plus e i
  have hj := count_add w (count_one w) hi ej
  obtain ⟨q,hq,sj⟩ := cd_mul w hs hj
  obtain ⟨m,hm,nm,cover⟩ := count_common_multiple w hq
  refine bv_map (bv_join w save (bv_keep hm nm)) ?_
  rintro p hp ⟨gain,miss⟩
  obtain ⟨c,hc,_,qc⟩ := (bds_bound w (.inl hp.1) hq).resolve_right
    (fun small => miss (cover p hp.1 hp.2.1 small))
  have qp : Within Q e o q p := ⟨c,hc,qc⟩
  have jq := be_mono w hj (be_pos w hs ns) (am_one_right w (cd_axis w hj))
    (aq_comm w sj (cd_axis w hj))
  obtain ⟨b,hb,jb⟩ := within_trans w jq qp
  obtain ⟨r,br⟩ := plus b e
  have bj := an_swap w jb
  refine ⟨b,r,hb,br,defect_assoc w br ej bj,?_⟩
  obtain ⟨l,_,dp⟩ := cd_mul w hd hp.1
  obtain ⟨_,_,sp⟩ := cd_mul w hs hp.1
  obtain ⟨_,_,sb⟩ := cd_mul w hs hb
  obtain ⟨_,lq⟩ := plus l q
  have low := bds_harmonic_add w (bo_inside w) qp lq (ad_right w grp ds dp am_one_left sp)
  have room := be_skip w lq (ag_distrib w bj sb sj sp) low
  intro a fa
  obtain ⟨z,sa,_⟩ := am_total w (cd_axis w hs) a
  have box := gain p a z l hp.1 hp.2.1 (cd_self w hp.1) fa sa dp
  exact be_drop w hs ns hb (data.2.1 p a hp.1 hp.2.1 fa) sa sb (be_extent w room box)

#print axioms bcv_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
