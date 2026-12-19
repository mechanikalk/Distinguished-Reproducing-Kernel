import HZProject

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- The sum of the old midpoint projections vanishes on every
    observer orthogonal to all their modes. -/
theorem hz_silent (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (sum : IndexSum Q o S G) (whole : HYSum Q e o F R N G W)
    (ry : HOSpace Q e o F R Y) (quiet : HZQuiet Q e o F R N S Y)
    (wy : HTPair Q e o F W Y x) : SameRow Q x o := by
  have valid := ho_valid ry
  obtain ⟨⟨_,val⟩,agree⟩ := whole.2 Y valid
  refine am_trans (agree _ _ wy val) ?_
  refine sum (fun S G => HZQuiet Q e o F R N S Y →
    ∀ x, G (HYTerm Q e o F R N Y) x → SameRow Q x o) ?_ ?_ quiet _ val
  · rintro _ _ rfl
    exact am_refl
  rintro S G h ih _ off t ⟨_,_,old,⟨U,V,B,ev,part,by'⟩,last⟩
  have ru := ho_valid ev.1.1.1
  obtain ⟨_,yu⟩ := ht_pair_total w idx valid ru
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru valid
  obtain ⟨_,scale⟩ := part.2.1
  have zero := (aq_star_zero w (ht_pair_star w idx yu uy)).mpr (off h (.inr rfl) U V ev _ yu)
  have blank := (am_zero w (scale Y valid _ _ uy by')).mpr (.inr zero)
  exact am_trans (am_rev ((rc_add_zero w blank).mp last)) (ih (fun g sg => off g (.inl sg)) _ old)

/-- The result obtained by subtracting the entire midpoint sum
    satisfies the same two tests as the successive projection. -/
theorem hz_split (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (seed : HOSpace Q e o F R N) (list : HYList Q e o S G k)
    (whole : HYSum Q e o F R N G W) :
    ∃ T, HZCut Q e o F R N S N T ∧ HYPlus Q e o F W T N := by
  obtain ⟨T,rt,_,plus⟩ := hz_difference w idx choose seed whole.1
  have rw := ho_valid whole.1.1
  refine ⟨T,⟨seed,rt,?_,?_⟩,plus⟩
  · intro h sh Y Z ev _ ty
    exact hz_cancel w idx rw (ho_valid seed) plus (ho_valid ev.1.1.1)
      (fun _ _ wy ny => am_congr w am_one_left (hy_hit w idx seed list whole sh ev _ _ wy ny)
        am_refl am_refl) ty
  intro Y ry quiet
  exact hz_retain w idx rw plus (ho_valid ry)
    (fun _ wy => hz_silent w idx list.1 whole ry quiet wy)

/-- The square previously inferred from a gap comparison is now
    measured on a specific remaining column and on every alternative. -/
theorem hz_gap (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (seed : HOSpace Q e o F R N) (nn : HTPair Q e o F N N e)
    (list : HYList Q e o S G k) (whole : HYSum Q e o F R N G W)
    (wn : HTPair Q e o F W N m) (mg : IntrinsicSum Q m g e)
    (cut : HZCut Q e o F R N S N T) :
    HYPlus Q e o F W T N ∧ HTPair Q e o F T N g ∧ HTPair Q e o F T T g := by
  obtain ⟨B,other,diff⟩ := hz_split w idx choose seed list whole
  have same := hz_unique w idx cut other
  have rt := ho_valid cut.2.1
  have rn := ho_valid seed
  have plus : HYPlus Q e o F W T N := by
    intro Y ry x y z wy ty ny
    obtain ⟨_,by'⟩ := ht_pair_total w idx (ho_valid other.2.1) ry
    exact (ag_rows w am_refl (hk_pair_change w idx same ty by') am_refl).mpr
      (diff _ ry _ _ _ wy by' ny)
  obtain ⟨_,tn⟩ := ht_pair_total w idx rt rn
  obtain ⟨_,tt⟩ := ht_pair_total w idx rt rt
  obtain ⟨_,nt⟩ := ht_pair_total w idx rn rt
  have eq := (an_group w).cancel (plus N rn _ _ _ wn tn nn) mg am_refl
  have et := am_star_congr w (ht_pair_star w idx tt tt) (ht_pair_star w idx nt tn)
    (cut.2.2.2 T cut.2.1 cut.2.2.1 _ _ tt nt)
  exact ⟨plus,hw_rows w tn eq,hw_rows w tt (am_trans et eq)⟩

#print axioms hz_silent
#print axioms hz_split
#print axioms hz_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
