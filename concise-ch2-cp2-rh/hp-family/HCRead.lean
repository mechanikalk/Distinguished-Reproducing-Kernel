import HBReturn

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
variable {N U V W B C D₁ E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {D₀ E₀ : X → X → Prop}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

variable {T₁ T₂ T₃ : X → X → X → Prop}
variable {J₀ : X → X → Prop}

variable {β : Type} {I' : β → Prop} {F' : (β → X → Prop) → X → Prop}
variable {R' : (β → X) → (β → X) → Prop}
variable {N' U' V' W' : (X × (β → X)) × (X × (β → X))}
variable {γ : Type} {I'' : γ → Prop} {F'' : (γ → X → Prop) → X → Prop}
variable {R'' : (γ → X) → (γ → X) → Prop}
variable {N'' U'' : (X × (γ → X)) × (X × (γ → X))}

/-- One existing action, a finite list without duplicate rows and an
    actual eigenpair at each listed value. No comparison between graphs. -/
def HCFrame (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) (G : (X → X → Prop) → X → Prop) : Prop :=
  IndexSum Q o I F ∧ HYChoose I X ∧ HOSpace Q e o F R N ∧
  (∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) ∧
  IndexSum Q o S G ∧ (∀ g h, S g → S h → SameRow Q g h → g = h) ∧
  ∀ h, S h → ∃ U V, HMEigen Q e o F R (HMCore Q e o F R N) h U V

/-- Read U on one line by finding a line observer that agrees against
    all tests there and reading that observer at the original midpoint. -/
def HCAt (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N U : (X × (α → X)) × (X × (α → X))) (h x : X) : Prop :=
  ∃ B, HBLine Q e o F R N h B x ∧
    ∀ Y y, HBLine Q e o F R N h Y y → HMSame Q e o F B U Y

theorem hc_at (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V) (core : HMCore Q e o F R N W) :
    ∃ x, HCAt Q e o F R N W h x := by
  have ru := ho_valid ev.1.1.1
  have rw := ho_valid core.1
  obtain ⟨_,uu,nu⟩ := ev.2.1
  obtain ⟨B,part⟩ := hw_part w idx rw ru uu nu
  obtain ⟨a,scale⟩ := part.2.1
  have cb := hy_keep w idx ev.1.1 part.1 scale
  obtain ⟨x,bn⟩ := ht_pair_total w idx part.1 (ho_valid seed)
  refine ⟨x,B,⟨cb,ha_signal w idx ev cb scale,bn⟩,?_⟩
  intro Y y line b c by' wy
  have ry := ho_valid line.1.1
  obtain ⟨_,test⟩ := ha_force w idx seed ev line.2.1
  obtain ⟨_,ub⟩ := ht_pair_total w idx ru part.1
  obtain ⟨_,uw⟩ := ht_pair_total w idx ru rw
  obtain ⟨_,bu⟩ := ht_pair_total w idx part.1 ru
  obtain ⟨_,wu⟩ := ht_pair_total w idx rw ru
  obtain ⟨_,yb⟩ := ht_pair_total w idx ry part.1
  obtain ⟨_,yw⟩ := ht_pair_total w idx ry rw
  have same := am_star_congr w (ht_pair_star w idx bu ub) (ht_pair_star w idx wu uw)
    (part.2.2 _ _ bu wu)
  exact am_star_congr w (ht_pair_star w idx yb by') (ht_pair_star w idx yw wy)
    (am_congr w (test _ cb _ _ ub yb) (test _ core _ _ uw yw) am_refl same)

theorem hc_axis (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (read : HCAt Q e o F R N W h x) : Aligned Q e x := by
  obtain ⟨_,line,_⟩ := read
  exact ht_pair_axis w idx line.2.2

theorem hc_single (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (rw : HTValid Q e W)
    (first : HCAt Q e o F R N W h x) (second : HCAt Q e o F R N W h y) :
    SameRow Q x y := by
  obtain ⟨B,left,l⟩ := first
  obtain ⟨C,right,r⟩ := second
  have rb := ho_valid left.1.1
  have rc := ho_valid right.1.1
  obtain ⟨_,bb⟩ := ht_pair_total w idx rb rb
  obtain ⟨_,cc⟩ := ht_pair_total w idx rc rc
  obtain ⟨_,bc⟩ := ht_pair_total w idx rb rc
  obtain ⟨_,cb⟩ := ht_pair_total w idx rc rb
  obtain ⟨_,wb⟩ := ht_pair_total w idx rw rb
  obtain ⟨_,wc⟩ := ht_pair_total w idx rw rc
  have eq := hm_two_tests w idx bb cc bc cb
    (am_trans (l _ _ left _ _ bb wb) (am_rev (r _ _ left _ _ cb wb)))
    (am_trans (r _ _ right _ _ cc wc) (am_rev (l _ _ right _ _ bc wc)))
  exact hk_pair_change w idx eq left.2.2 right.2.2

/-- Even a zero line observer is perpendicular to every distinct line. -/
theorem hc_off (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V) (other : HMEigen Q e o F R (HMCore Q e o F R N) g Y Z)
    (diff : ¬ SameRow Q h g) (left : HBLine Q e o F R N h B x)
    (right : HBLine Q e o F R N g C y) (bc : HTPair Q e o F B C m) :
    SameRow Q m o := by
  have ru := ho_valid ev.1.1.1
  have rc := ho_valid right.1.1
  obtain ⟨_,yu⟩ := ht_pair_total w idx (ho_valid other.1.1.1) ru
  obtain ⟨_,cu⟩ := ht_pair_total w idx rc ru
  obtain ⟨_,uc⟩ := ht_pair_total w idx ru rc
  obtain ⟨_,l⟩ := ha_force w idx seed ev left.2.1
  obtain ⟨_,r⟩ := ha_force w idx seed other right.2.1
  have zero := ht_orthogonal w idx (hk_full w idx (hm_full w idx other)).1
    (hk_full w idx (hm_full w idx ev)).1 (fun gh => diff (am_rev gh)) yu
  have off := (am_zero w (r _ ev.1.1 _ _ yu cu)).mpr (.inr zero)
  exact (am_zero w (l _ right.1 _ _ uc bc)).mpr
    (.inr ((aq_star_zero w (ht_pair_star w idx cu uc)).mpr off))

#print axioms HCFrame
#print axioms HCAt
#print axioms hc_at
#print axioms hc_axis
#print axioms hc_single
#print axioms hc_off
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
