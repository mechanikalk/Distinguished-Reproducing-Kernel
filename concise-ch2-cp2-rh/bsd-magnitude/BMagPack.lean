import BLfReturn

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

/-- Charge each source entry to a target entry of at least its value.
    Distinct source positions cannot charge the same target row.
    Removing just the last image lets the earlier charges use the
    same witnesses without a decision rule for the relation. -/
theorem bmag_pack (w : rw_marked Q e o f M D P) {R : X → X → Prop}
    (data : BOData Q e o F) (out : BOData Q e o G)
    (pos : ∀ j y, rc_count Q e o j → ¬ SameRow Q j o → G j y → rc_count Q e o y)
    (src : BOScan Q e o F o n x) (dst : BOScan Q e o G o m y)
    (map : ∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → F i u →
      ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j m ∧ R i j ∧
        ∀ v, G j v → Within Q e o u v)
    (inj : ∀ i j a b, R i a → R j b → SameRow Q a b → SameRow Q i j) :
    Within Q e o x y := by
  have hn := src (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ step _ => rc_succ hi step)
  have hm := dst (fun i _ => rc_count Q e o i) (fun _ _ io _ => rc_null io)
    (fun _ _ _ _ hi _ step _ => rc_succ hi step)
  refine rc_induct hn (fun n => ∀ x (H : X → X → Prop) y,
    BOScan Q e o F o n x → BOData Q e o H →
    (∀ j y, rc_count Q e o j → ¬ SameRow Q j o → H j y → rc_count Q e o y) →
    BOScan Q e o H o m y →
    (∀ i u, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n → F i u →
      ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j m ∧ R i j ∧
        ∀ v, H j v → Within Q e o u v) → Within Q e o x y) ?_ ?_ x G y src out pos dst map
  · intro n no x H y read _ nonneg scan _
    have hy := (biv_seen w scan (fun i v hi ni _ => nonneg i v hi ni)).1
    exact ⟨y,hy,an_swap w ((rc_add_zero w (bk_empty w no read)).mpr am_refl)⟩
  intro a b ha ih ab x H y read values nonneg scan images
  have hb := rc_succ ha ab
  have nb := roc_live w ha ab
  obtain ⟨z,old⟩ := bo_exists w data (rc_null am_refl) ha
  obtain ⟨u,bu⟩ := data.1 b hb nb
  obtain ⟨p,hp,np,pm,bp,charge⟩ := images b u hb nb (bo_inside w) bu
  have test : BFsTest Q e o (fun i => SameRow Q i p) :=
    ⟨fun i _ _ => hs_row_cases w i p,
      fun _ _ _ _ ij => ⟨am_trans (am_rev ij),am_trans ij⟩⟩
  have keep := bfs_keep w values test
  have drop := bfs_keep w values (bfs_neg test)
  obtain ⟨s,one⟩ := bo_exists w keep (rc_null am_refl) hm
  obtain ⟨t,rest⟩ := bo_exists w drop (rc_null am_refl) hm
  have sum := bk_sum w drop values (bfs_add w values test) one rest scan
  obtain ⟨v,pv⟩ := values.1 p hp np
  have vs := bqr_single w keep hp np pm (.inl ⟨am_refl,pv⟩)
    (fun _ _ _ _ _ ne hit => (hit.resolve_left (fun bad => ne bad.1)).2) one
  have tv := an_swap w ((ag_rows w (am_rev vs) am_refl am_refl).mp sum)
  refine bds_harmonic_add w (ih z _ t old drop ?_ rest ?_) (charge v pv)
    (bk_next w data ha ab old bu read) tv
  · rintro j r hj nj (⟨_,jr⟩|⟨_,ro⟩)
    · exact nonneg j r hj nj jr
    exact rc_null ro
  intro i u hi ni ia iu
  obtain ⟨j,hj,nj,jm,ij,paid⟩ :=
    images i u hi ni (within_trans w ia ⟨e,count_one w,ab⟩) iu
  have ne : ¬ SameRow Q j p := by
    intro jp
    obtain ⟨d,hd,id'⟩ := ia
    exact read_no_back w ⟨e,count_one w,am_one_live w,ab⟩
      ⟨d,hd,(ag_rows w (inj i b j p ij bp jp) am_refl am_refl).mp id'⟩
  exact ⟨j,hj,nj,jm,ij,fun r hit => paid r (hit.resolve_right (fun bad => bad.1 ne)).2⟩

#print axioms bmag_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
