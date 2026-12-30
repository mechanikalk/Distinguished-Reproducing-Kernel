import BSzBound
import BSzCover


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

/-- A single count bounds every retained entry. The comparison scan is
    exactly that count times the stopped indicator scan. -/
theorem bsz_weight (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) (src : BOData Q e o F)
    (hb : rc_count Q e o b)
    (bound : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → BSzStop Q e o W n →
      F n x → Within Q e o x b) : BSzFlat Q e o (BSzKeep Q e o W F) := by
  have data := (bin_layer w (ba_ones w) path).2
  have constant : BOData Q e o (fun _ y => SameRow Q y b) :=
    ⟨fun _ _ _ => ⟨b,am_refl⟩,fun _ _ _ _ yb => .inl (count_move w hb (am_rev yb)),
      fun _ _ _ _ _ _ _ xb yb => am_trans xb (am_rev yb)⟩
  have out := bsz_keep w data constant
  have le : ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
      BSzKeep Q e o W F n x → BSzKeep Q e o W (fun _ z => SameRow Q z b) n y →
      Within Q e o x y := by
    rintro n x y hn nn (⟨stop,nx⟩|⟨more,xo⟩) (⟨yes,yb⟩|⟨no,yo⟩)
    · obtain ⟨a,ha,xa⟩ := bound n x hn nn stop nx
      exact ⟨a,ha,(ag_rows w am_refl am_refl (am_rev yb)).mp xa⟩
    · exact (no stop).elim
    · exact (more yes).elim
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans xo (am_rev yo))⟩
  have scale : ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
      BSzKeep Q e o W (BAOnes Q e) n x → BSzKeep Q e o W (fun _ z => SameRow Q z b) n y →
      am_mul Q e o b x y := by
    rintro n x y _ _ (⟨stop,xe⟩|⟨more,xo⟩) (⟨yes,yb⟩|⟨no,yo⟩)
    · exact am_move w (am_one_right w (cd_axis w hb)) am_refl (am_rev xe) (am_rev yb)
    · exact (no stop).elim
    · exact (more yes).elim
    obtain ⟨z,bx,_⟩ := am_total w (cd_axis w hb) x
    exact am_move w bx am_refl am_refl (am_trans ((am_zero w bx).mpr (.inr xo)) (am_rev yo))
  intro k hk
  obtain ⟨j,hj,kb⟩ := cd_mul w hk hb
  obtain ⟨c,hc,done⟩ := bsz_cover w path j hj
  refine ⟨c,hc,?_⟩
  intro n u v hn cn scan ku
  obtain ⟨x,left⟩ := bo_exists w (bsz_keep w data (ba_ones w)) (rc_null am_refl) hn
  obtain ⟨y,right⟩ := bo_exists w out (rc_null am_refl) hn
  obtain ⟨z,ky,_⟩ := am_total w (cd_axis w hk) y
  have by' := bl_fold_scale w out (cd_axis w hb) scale left right
  exact within_trans w (be_mono w hk (bsz_scan_le w (bsz_keep w data src) out le scan right) ku ky)
    (done n x z hn cn left (am_compose w kb by' ky))

/-- All the last multiplicities together have a sublinear first sum and
    a subquadratic second sum. No hypothesis on the signed totals occurs. -/
theorem bsz_small (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) :
    BSzFlat Q e o (BSzKeep Q e o W W) ∧ BOThin Q e o (BSzKeep Q e o W W) := by
  have data := (bin_layer w (ba_ones w) path).2
  obtain ⟨b,hb,bound⟩ := bsz_bound w path
  have flat := bsz_weight w path data hb bound
  refine ⟨flat,bsz_flat_thin w (bsz_keep w data data) ?_ flat⟩
  rintro n x hn nn (⟨_,nx⟩|⟨_,xo⟩)
  · exact bsz_pos w path n x hn nn nx
  exact rc_null xo

#print axioms bsz_weight
#print axioms bsz_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
