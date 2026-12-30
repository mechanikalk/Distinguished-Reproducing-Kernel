import BFsPass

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

/-- A pass starting at the cut and one starting at the full row
    are compared after imposing the same test on their outputs. -/
theorem bfs_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ I, BORepeat Q e o (BSpCut Q e o p (BUCoeff Q e o A B h)) i I ∧
      ∀ j, (BOFades Q e o (BFsKeep Q o C G) j ↔ BOFades Q e o (BFsKeep Q o C I) j) := by
  obtain ⟨hh,⟨b,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have law := bu_law w hA hB hh
  have src := bu_data w law
  have cut := bsp_cut_data w src hp
  obtain ⟨hi,data⟩ := bo_layer w src path
  rcases cd_decide w hp.1 hh with hit|miss
  · obtain ⟨I,back⟩ := bo_supply (F := BSpCut Q e o p (BUCoeff Q e o A B h)) hi
    refine ⟨I,back,bfs_equal w data (bo_layer w cut back).2 ok
      ((bo_layers w src cut path back am_refl).mpr ?_)⟩
    rintro n x y hn nn nx (⟨pn,yo⟩|⟨_,ny⟩)
    · exact am_trans (bu_omit w law hp hit pn nx) (am_rev yo)
    exact src.2.2 _ _ _ _ hn nn am_refl nx ny
  have odd : ¬ SameRow Q p b := fun pb => miss (cd_move w bh (am_rev pb) am_refl)
  obtain ⟨a,fp⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨box,col⟩ := bfs_column w hA hB hh hp miss fp
  have ha := be_integer w box
  obtain ⟨I,back,rel⟩ := be_walk w src cut hp.1 hp.2.1 ha col path
  exact ⟨I,back,be_fades w (bfs_keep w data ok) (bfs_keep w (bo_layer w cut back).2 ok)
    hp two odd box (bfs_filter w hp ha ok stable rel)⟩

/-- Deleting the prime before the remaining passes or after them
    costs one spaced difference per pass. Retain the same indices. -/
theorem bfs_cut (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (j : X) :
    BOFades Q e o (BFsKeep Q o C G) j ↔
      BOFades Q e o (BFsKeep Q o C (BSpCut Q e o p G)) j := by
  have src := (bu_reading w hA hB mask).1
  let compare := fun U : X → X → Prop => BOData Q e o U ∧
    ∀ r V, BORepeat Q e o U r V →
      ∃ W, BORepeat Q e o (BSpCut Q e o p U) r W ∧
        ∀ k, (BOFades Q e o (BFsKeep Q o C V) k ↔ BOFades Q e o (BFsKeep Q o C W) k)
  have pair : compare G := by
    refine path (fun _ => compare) (fun _ _ =>
      ⟨src,fun _ _ => bfs_start w hA hB mask hp ok stable⟩) ?_
    rintro _ _ U ⟨data,ih⟩ _
    have div := bo_repeat_data w data
    have cut := bsp_cut_data w data hp
    have out := bo_repeat_data w cut
    refine ⟨div,?_⟩
    intro r V next
    have hr := (bo_layer w div next).1
    obtain ⟨s,er⟩ := (an_group w).reversible.toProbeSum.total e r
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    obtain ⟨R,old,first⟩ := ih s V (bsp_join w (bo_more (bo_begin am_refl) oe) next er)
    obtain ⟨S,back⟩ := bo_supply (F := BODiv Q e o (BSpCut Q e o p U)) hr
    have same := (bo_layers w cut cut old
      (bsp_join w (bo_more (bo_begin am_refl) oe) back er) am_refl).mpr
      (fun n _ _ hn nn => cut.2.2 n n _ _ hn nn am_refl)
    have second := bfs_equal w (bo_layer w cut old).2 (bo_layer w out back).2 ok same
    obtain ⟨W,last,third⟩ := bfs_walk w out (bsp_cut_data w div hp) hp ok stable
      (bsp_cut_div w data hp) back
    exact ⟨W,last,fun k => (first k).trans ((second k).trans (third k))⟩
  obtain ⟨W,end',eq⟩ := pair.2 o G (bo_begin am_refl)
  have cut := bsp_cut_data w pair.1 hp
  have agree := (bo_layers w cut cut end' (bo_begin am_refl) am_refl).mpr
    (fun n _ _ hn nn => cut.2.2 n n _ _ hn nn am_refl)
  exact (eq j).trans (bfs_equal w (bo_layer w cut end').2 cut ok agree j)

#print axioms bfs_start
#print axioms bfs_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
