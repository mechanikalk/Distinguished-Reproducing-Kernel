import BZcStep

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

theorem bzc_walk_start (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (hp : CountPrime Q e o p)
    (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (rel : BEFilter Q e o p a F (BSpCut Q e o p F))
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (uj : rpow_at Q e o u j r) (good : BZcPrime Q e o j s u p a)
    (left : BORepeat Q e o F i G) (right : BORepeat Q e o (BSpCut Q e o p F) i H)
    (hc : rc_count Q e o c) (rc : am_mul Q e o r c d)
    (band : BZcBand Q e o j s c (BFsKeep Q o C H)) :
    BZcBand Q e o j s d (BFsKeep Q o C G) := by
  obtain ⟨b,l,hb,box,pp,small,big,rest⟩ := good
  have cut := bsp_cut_data w src hp
  have ha := be_integer w box
  obtain ⟨I,other,filter⟩ := be_walk w src cut hp.1 hp.2.1 ha rel left
  have same := (bo_layers w cut cut other right am_refl).mpr
    (fun n _ _ hn nn => cut.2.2 n n _ _ hn nn am_refl)
  have agree : BOAgree Q e o (BFsKeep Q o C I) (BFsKeep Q o C H) := by
    rintro n y z hn nn (⟨yes,iy⟩|⟨no,yo⟩) hz
    · exact same n y z hn nn iy (hz.resolve_right (fun bad => bad.1 yes)).2
    exact am_trans yo (am_rev (hz.resolve_left (fun bad => no bad.1)).2)
  have data := bfs_keep w (bo_layer w src left).2 ok
  have mid := bfs_keep w (bo_layer w cut other).2 ok
  have out := bfs_keep w (bo_layer w cut right).2 ok
  exact bzc_filter w data mid hp (bfs_filter w hp ha ok stable filter) hs sj ee ve uj
    ⟨b,l,hb,box,pp,small,big,rest⟩ hc rc (bzc_move w out agree band)

/-- The cost is chosen before selecting either the new prime or the
    other primes in the support. Each actual pass contributes once. -/
theorem bzc_walk (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (uj : rpow_at Q e o u j r) :
    ∃ l, rc_count Q e o l ∧
    ∀ p a C, CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCoeff Q e o A B h p a →
      BZcPrime Q e o j s u p a → BFsTest Q e o C → BFsStable Q e o p C →
      ∀ c d, rc_count Q e o c → am_mul Q e o l c d →
      BZcBand Q e o j s c (BFsKeep Q o C (BSpCut Q e o p G)) →
      BZcBand Q e o j s d (BFsKeep Q o C G) := by
  have src := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  have hr := bmo_count w (rc_succ (rc_succ (count_one w) ee) ve) uj
  let result := fun (_ : X) (U : X → X → Prop) =>
    BOData Q e o U ∧ ∃ l, rc_count Q e o l ∧
    ∀ p a C, CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCoeff Q e o A B h p a →
      BZcPrime Q e o j s u p a → BFsTest Q e o C → BFsStable Q e o p C →
      ∀ n V W, BORepeat Q e o U n V → BORepeat Q e o (BSpCut Q e o p U) n W →
      ∀ c d, rc_count Q e o c → am_mul Q e o l c d →
      BZcBand Q e o j s c (BFsKeep Q o C W) → BZcBand Q e o j s d (BFsKeep Q o C V)
  have restore : result i G := by
    refine path result ?_ ?_
    · intro m _
      refine ⟨src,r,hr,?_⟩
      intro p a C hp keep pa good ok stable n V W left right c d hc rc band
      exact bzc_walk_start w src hp ok stable (bfs_column w hA hB hh hp keep pa).2
        hs sj ee ve uj good left right hc rc band
    rintro m z U ⟨data,l,hl,ih⟩ _
    obtain ⟨y,hy,lr⟩ := cd_mul w hl hr
    have div := bo_repeat_data w data
    refine ⟨div,y,hy,?_⟩
    intro p a C hp keep pa good ok stable n V W left right c d hc yc band
    have cut := bsp_cut_data w div hp
    have out := bo_repeat_data w (bsp_cut_data w data hp)
    obtain ⟨I,back,diff⟩ := bge_walk w out cut hp (bsp_cut_div w data hp) right
    have first := bfs_keep w (bo_layer w out back).2 ok
    have last := bfs_keep w (bo_layer w cut right).2 ok
    obtain ⟨q,hq,rc⟩ := cd_mul w hr hc
    have save : BZcSafe Q e o j s u p e := by
      obtain ⟨_,_,_,_,_,_,_,pay⟩ := good
      exact pay
    have step := bzc_diff w first last hp (bfs_diff w hp ok stable diff)
      hs sj ee ve uj save hc rc band
    obtain ⟨g,en⟩ := (an_group w).reversible.toProbeSum.total e n
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact ih p a C hp keep pa good ok stable g V I
      (bsp_join w (bo_more (bo_begin am_refl) oe) left en)
      (bsp_join w (bo_more (bo_begin am_refl) oe) back en)
      q d hq (bhc_assoc w lr rc yc) step
  obtain ⟨l,hl,step⟩ := restore.2
  exact ⟨l,hl,fun p a C hp keep pa good ok stable =>
    step p a C hp keep pa good ok stable o G _ (bo_begin am_refl) (bo_begin am_refl)⟩

#print axioms bzc_walk_start
#print axioms bzc_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
