import BZeFilter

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

/-- A masked column vanishes on the starting row. The other columns
    satisfy the signed two-step identity before taking any divisor sums. -/
theorem bze_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (pp : am_mul Q e o p p q) (qq : am_mul Q e o q q t)
    (qr : am_mul Q e o q t r) (large : Within Q e o r j) :
    ∃ l, rc_count Q e o l ∧ ∀ C, BFsTest Q e o C → BFsStable Q e o p C →
      ∀ n V W, BORepeat Q e o (BUCoeff Q e o A B h) n V →
        BORepeat Q e o (BSpCut Q e o p (BUCoeff Q e o A B h)) n W →
      ∀ c d, rc_count Q e o c → am_mul Q e o l c d →
      BZcBand Q e o j s c (BFsKeep Q o C W) → BZcBand Q e o j s d (BFsKeep Q o C V) := by
  obtain ⟨hh,⟨b,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have law := bu_law w hA hB hh
  have src := bu_data w law
  have cut := bsp_cut_data w src hp
  rcases cd_decide w hp.1 hh with hit|miss
  · refine ⟨e,count_one w,?_⟩
    intro C ok _ i G H left right c d _ ec band
    have same : BOAgree Q e o G H := by
      refine (bo_layers w src cut left right am_refl).mpr ?_
      rintro n x y hn nn nx (⟨pn,yo⟩|⟨_,ny⟩)
      · exact am_trans (bu_omit w law hp hit pn nx) (am_rev yo)
      exact src.2.2 _ _ _ _ hn nn am_refl nx ny
    have agree : BOAgree Q e o (BFsKeep Q o C G) (BFsKeep Q o C H) := by
      rintro n y z hn nn (⟨yes,iy⟩|⟨no,yo⟩) hz
      · exact same n y z hn nn iy (hz.resolve_right (fun bad => bad.1 yes)).2
      exact am_trans yo (am_rev (hz.resolve_left (fun bad => no bad.1)).2)
    have out := bfs_keep w (bo_layer w cut right).2 ok
    have cd := am_congr w am_one_left ec am_refl am_refl
    intro n x hn nn scan
    obtain ⟨a,u,v,z,ha,box,au,nv,cv,le⟩ := bzc_move w out agree band n x hn nn scan
    exact ⟨a,u,v,z,ha,box,au,nv,am_move w cv cd am_refl am_refl,le⟩
  have odd : ¬ SameRow Q p b := fun pb => miss (cd_move w bh (am_rev pb) am_refl)
  obtain ⟨l,hl,pay⟩ := bze_filter w hp two odd hs sj pp qq qr large
  obtain ⟨a,fp⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨box,rel⟩ := bfs_column w hA hB hh hp miss fp
  refine ⟨l,hl,?_⟩
  intro C ok stable i G H left right c d hc lc band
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
  exact pay a _ _ data mid box (bfs_filter w hp ha ok stable filter)
    c d hc lc (bzc_move w out agree band)

#print axioms bze_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
