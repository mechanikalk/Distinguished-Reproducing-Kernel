import HAReturn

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

/-- Keep observers on the family determined by the original midpoint.
    Include the zero reading. -/
def HBLine (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (h : X) (B : (X × (α → X)) × (X × (α → X))) (x : X) : Prop :=
  HMCore Q e o F R N B ∧ HASignal Q e o F R N h B ∧ HTPair Q e o F B N x

/-- Two initial readings and their actual pairing on the same graph. -/
def HBGram (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (h x y m : X) : Prop :=
  ∃ B C, HBLine Q e o F R N h B x ∧ HBLine Q e o F R N h C y ∧ HTPair Q e o F B C m

/-- Every successor stays on this line. Its tests throughout the
    determined family are the old readings multiplied by h. -/
theorem hb_step (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (seed : HOSpace Q e o F R N)
    (read : HBLine Q e o F R N h B x) (bc : HOAction Q e o F R B C) :
    (∀ Y, HMCore Q e o F R N Y → HMRead Q e o F h B C Y) ∧
    ∃ y, am_mul Q e o h x y ∧ HBLine Q e o F R N h C y := by
  have rb := ho_valid bc.1
  have onPath : ∀ Y, HMOrbit Q e o F R N Y → HMRead Q e o F h B C Y := by
    intro Y path a b by' cy
    obtain ⟨Z,yz⟩ := total Y (hm_seen seed path)
    obtain ⟨_,bz⟩ := ht_pair_total w idx rb (ho_valid yz.2.1)
    exact am_move w (read.2.1.2 Y Z path yz _ _ by' bz) am_refl am_refl
      (am_rev ((hk_symmetry w idx bc).2.2 _ _ yz _ _ cy bz))
  obtain ⟨y,cn⟩ := ht_pair_total w idx (ho_valid bc.2.1) (ho_valid seed)
  refine ⟨fun _ cy => cy.2 h B C bc.1 bc.2.1 onPath,y,
    onPath N (fun _ start _ => start) _ _ read.2.2 cn,
    hm_stable w idx total seed read.1 bc,⟨bc.2.1,?_⟩,cn⟩
  intro Y Z path yz a b cy cz
  obtain ⟨_,by'⟩ := ht_pair_total w idx rb (ho_valid yz.1)
  obtain ⟨_,bz⟩ := ht_pair_total w idx rb (ho_valid yz.2.1)
  exact packet_commute w (onPath _ path _ _ by' cy)
    (read.2.1.2 _ _ path yz _ _ by' bz) (onPath _ (hm_step path yz) _ _ bz cz)

/-- The projected component reads the second observer just as the
    original midpoint does. Compare both with a single old mode. -/
theorem hb_pair (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (part : HWPart Q e o F N U W) (wn : HTPair Q e o F W N r)
    (left : HBLine Q e o F R N h B x) (right : HBLine Q e o F R N h C y)
    (bc : HTPair Q e o F B C m) (star : am_star Q e o y z) :
    ∃ t, am_mul Q e o x z t ∧ am_mul Q e o r m t := by
  have ru := ho_valid ev.1.1.1
  have rc := ho_valid right.1.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru (ho_valid seed)
  obtain ⟨u,uc⟩ := ht_pair_total w idx ru rc
  obtain ⟨_,cw⟩ := ht_pair_total w idx rc part.1
  obtain ⟨_,wc⟩ := ht_pair_total w idx part.1 rc
  have yw := ha_keep w idx seed ev part right.2.1 right.2.2 cw
  have wz := hw_rows w wc (am_star_congr w (ht_pair_star w idx cw wc) star (am_rev yw))
  obtain ⟨a,test⟩ := ha_force w idx seed ev left.2.1
  obtain ⟨c,scale⟩ := part.2.1
  have ax := test _ (hm_seed_core seed) _ _ un left.2.2
  have ab := test _ right.1 _ _ uc bc
  have cr := scale _ (ho_valid seed) _ _ un wn
  have cz := scale _ rc _ _ uc wz
  obtain ⟨_,ac,_⟩ := am_total w (ad_axis w ax) c
  obtain ⟨v,uv,_⟩ := am_total w (ht_pair_axis w idx un) u
  obtain ⟨t,mul,_⟩ := am_total w (am_closed w ac (ad_axis w cr)) v
  exact ⟨t,aq_quad w ac uv ax cz mul,aq_quad w (aq_comm w ac (ad_axis w cr)) uv cr ab mul⟩

#print axioms HBLine
#print axioms HBGram
#print axioms hb_step
#print axioms hb_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
