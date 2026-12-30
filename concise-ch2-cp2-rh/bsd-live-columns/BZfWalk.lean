import BZeModel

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

/-- Move the original cut through every pass before restricting both
    rows. A masked prime changes no input. At a retained prime the
    multiplier is the original reading and retains its bound by p. -/
theorem bzf_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (left : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (right : BORepeat Q e o (BSpCut Q e o p (BUCoeff Q e o A B h)) i H) :
    BOAgree Q e o (BFsKeep Q o C G) (BFsKeep Q o C H) ∨
      ∃ a, Box Q e o a p ∧ BEFilter Q e o p a (BFsKeep Q o C G) (BFsKeep Q o C H) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have law := bu_law w hA hB hh
  have src := bu_data w law
  have cut := bsp_cut_data w src hp
  rcases cd_decide w hp.1 hh with ph|keep
  · have same : BOAgree Q e o G H := by
      refine (bo_layers w src cut left right am_refl).mpr ?_
      rintro n x y hn nn nx (⟨pn,yo⟩|⟨_,ny⟩)
      · exact am_trans (bu_omit w law hp ph pn nx) (am_rev yo)
      exact src.2.2 n n x y hn nn am_refl nx ny
    left
    rintro n x y hn nn (⟨yes,nx⟩|⟨no,xo⟩) ny
    · exact same n x y hn nn nx (ny.resolve_right (fun bad => bad.1 yes)).2
    exact am_trans xo (am_rev (ny.resolve_left (fun bad => no bad.1)).2)
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨box,rel⟩ := bfs_column w hA hB hh hp keep pa
  have ha := be_integer w box
  obtain ⟨I,other,filter⟩ := be_walk w src cut hp.1 hp.2.1 ha rel left
  have same := (bo_layers w cut cut other right am_refl).mpr
    (fun n _ _ hn nn => cut.2.2 n n _ _ hn nn am_refl)
  refine .inr ⟨a,box,bfs_filter w hp ha ok stable ?_⟩
  intro n x y z t hn nn nx first second nt
  obtain ⟨v,nv⟩ := (bo_layer w cut other).2.1 n hn nn
  obtain ⟨l,r,s,pz,ay,xl,vr⟩ := filter n x y z v hn nn nx first second nv
  exact ⟨l,r,s,pz,ay,xl,(ag_rows w (same n v t hn nn nv nt) am_refl am_refl).mp vr⟩

/-- At depth i, cutting the observed support at p amounts to the
    initial comparison followed by i signed differences at p.
    The count and the actual row are kept together at each step. -/
theorem bzf_walk (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (hu : rc_count Q e o u) (pu : CountDvd Q e o p u)
    (T : X → (X → X → Prop) → Prop)
    (start : ∀ m V, SameRow Q m o → BOData Q e o V →
      (BOAgree Q e o (BFsKeep Q o (BFsInside Q e o u) G) V ∨
        ∃ a, Box Q e o a p ∧ BEFilter Q e o p a (BFsKeep Q o (BFsInside Q e o u) G) V) →
      T m V)
    (step : ∀ m j V W, rc_count Q e o m → IntrinsicSum Q m e j →
      BOData Q e o V → BOData Q e o W → BSpDiff Q e o p V W → T m V → T j W) :
    T i (BFsKeep Q o (BFsInside Q e o u) (BSpCut Q e o p G)) := by
  have src := (bu_reading w hA hB mask).1
  have ok := bfs_inside w hu
  have stable := bfs_stable w hp hu pu
  let result := fun (m : X) (U : X → X → Prop) =>
    rc_count Q e o m ∧ BOData Q e o U ∧
      ∀ n W, BORepeat Q e o U n G → BORepeat Q e o (BSpCut Q e o p U) n W →
        T m (BFsKeep Q o (BFsInside Q e o u) W)
  have all : result i G := by
    refine path result ?_ ?_
    · intro m mo
      refine ⟨rc_null mo,src,?_⟩
      intro n W left right
      have out := (bo_layer w (bsp_cut_data w src hp) right).2
      exact start m _ mo (bfs_keep w out ok) (bzf_start w hA hB mask hp ok stable left right)
    rintro m j U ⟨hm,data,prev⟩ mj
    have div := bo_repeat_data w data
    refine ⟨rc_succ hm mj,div,?_⟩
    intro n W left right
    have cut := bsp_cut_data w div hp
    have out := bo_repeat_data w (bsp_cut_data w data hp)
    obtain ⟨I,back,diff⟩ := bge_walk w out cut hp (bsp_cut_div w data hp) right
    obtain ⟨g,en⟩ := (an_group w).reversible.toProbeSum.total e n
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact step m j _ _ hm mj (bfs_keep w (bo_layer w out back).2 ok)
      (bfs_keep w (bo_layer w cut right).2 ok) (bfs_diff w hp ok stable diff)
      (prev g I (bsp_join w (bo_more (bo_begin am_refl) oe) left en)
        (bsp_join w (bo_more (bo_begin am_refl) oe) back en))
  exact all.2.2 o _ (bo_begin am_refl) (bo_begin am_refl)

#print axioms bzf_start
#print axioms bzf_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
