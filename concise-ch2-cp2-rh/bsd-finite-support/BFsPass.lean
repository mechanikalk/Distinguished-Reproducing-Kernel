import BFsKeep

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

/-- A row agreement may be read through the identical restriction,
    followed by any requested additional number of divisor passes. -/
theorem bfs_equal (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (ok : BFsTest Q e o C)
    (agree : BOAgree Q e o F G) (j : X) :
    BOFades Q e o (BFsKeep Q o C F) j ↔ BOFades Q e o (BFsKeep Q o C G) j := by
  refine be_finite_fades w (bfs_keep w data ok) (bfs_keep w out ok) ?_ j
  rintro n x y hn nn (⟨yes,fx⟩|⟨no,xo⟩) right
  · exact agree n x y hn nn fx (right.resolve_right (fun bad => bad.1 yes)).2
  exact am_trans xo (am_rev (right.resolve_left (fun bad => no bad.1)).2)

/-- Carry the spaced difference through any remaining passes before
    restricting both rows. A subsequent pass is allowed after restriction. -/
theorem bfs_walk (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (rel : BSpDiff Q e o p F G) (path : BORepeat Q e o F i H) :
    ∃ I, BORepeat Q e o G i I ∧ ∀ j,
      (BOFades Q e o (BFsKeep Q o C H) j ↔ BOFades Q e o (BFsKeep Q o C I) j) := by
  have pair : BOData Q e o H ∧ ∃ I, BORepeat Q e o G i I ∧ BSpDiff Q e o p H I := by
    refine path (fun i H => BOData Q e o H ∧
      ∃ I, BORepeat Q e o G i I ∧ BSpDiff Q e o p H I)
      (fun _ io => ⟨data,G,bo_begin io,rel⟩) ?_
    rintro _ _ R ⟨src,S,prev,old⟩ step
    exact ⟨bo_repeat_data w src,_,bo_more prev step,
      bsp_diff_pass w src (bo_layer w out prev).2 hp old⟩
  obtain ⟨src,I,prev,diff⟩ := pair
  have l := bfs_keep w src ok
  have r := bfs_keep w (bo_layer w out prev).2 ok
  have move := bfs_diff w hp ok stable diff
  exact ⟨I,prev,fun _ => ⟨bsp_diff_fades w l r hp move,bsl_diff_fades w l r hp move⟩⟩

/-- At a retained prime the literal cut is the output of the two
    original column steps, including every power of that prime. -/
theorem bfs_column (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (fp : BUCoeff Q e o A B h p a) :
    Box Q e o a p ∧ BEFilter Q e o p a (BUCoeff Q e o A B h)
      (BSpCut Q e o p (BUCoeff Q e o A B h)) := by
  obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
  have law := bu_law w hA hB hg
  have data := bu_data w law
  obtain ⟨box,rel⟩ := be_column w hA hB hh hp keep ph fp
  refine ⟨box,?_⟩
  intro n x y z t hn nn nx shift twice val
  obtain ⟨u,nu⟩ := data.1 n hn nn
  have ut : SameRow Q u t := by
    rcases val with ⟨pn,to'⟩|⟨miss,nt⟩
    · exact am_trans (bu_omit w law hp ⟨h,hh,ph⟩ pn nu) (am_rev to')
    have avoid : BSpAvoid Q e o p n := fun q hq qn qp =>
      miss (cd_move w qn (bhc_prime w hq hp qp) am_refl)
    exact bu_unique w law nu (bsp_base w hh hp.1 ph avoid nt)
  obtain ⟨l,r,s,pz,ay,xl,ur⟩ := rel n x y z u hn nn nx shift twice nu
  exact ⟨l,r,s,pz,ay,xl,(ag_rows w ut am_refl am_refl).mp ur⟩

#print axioms bfs_equal
#print axioms bfs_walk
#print axioms bfs_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
