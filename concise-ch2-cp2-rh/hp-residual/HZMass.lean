import HZGap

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

/-- If the remaining generator is itself a mode, it is already
    its entire projection of the original unit. -/
theorem hz_single (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (cut : HZCut Q e o F R N S N T) (tt : HTPair Q e o F T T g)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h T V)
    (entry : ∃ Y Z s r, HWShare Q e o I F R N Y Z h s ∧
      IntrinsicSum Q r r s ∧ am_mul Q e o b r e) : am_mul Q e o b g e := by
  obtain ⟨Y,Z,s,r,one,rr,br⟩ := entry
  obtain ⟨_,_,_,_,_,_,_,_,all,_⟩ := one
  have part : HWPart Q e o F N T T :=
    ⟨ho_valid cut.2.1,⟨e,fun _ _ _ _ tx ty =>
      am_move w am_one_left am_refl am_refl (hm_pair_single w idx tx ty)⟩,
      cut.2.2.2 T cut.2.1 cut.2.2.1⟩
  have gg := ((all T V ev).2.2 g).mp ⟨T,part,tt⟩
  exact am_move w br am_refl (ri_half_unique w rr gg am_refl) am_refl

/-- The direction left by all the individual projections belongs to
    the same measured space. Every possible result has the same square. -/
def HZMass (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) (G : (X → X → Prop) → X → Prop) (k b : X) : Prop :=
  HZProject Q e o I F R N S ∧
  ∃ W m g l, HYSum Q e o F R N G W ∧ HTPair Q e o F W W m ∧
    am_mul Q e o b m k ∧ IntrinsicSum Q m g e ∧ ro_real_square Q e o g ∧
    am_mul Q e o b g l ∧ IntrinsicSum Q k l b ∧
    (SameRow Q g o ↔ SameRow Q k b) ∧
    (∃ T, HZCut Q e o F R N S N T) ∧
    ∀ T, HZCut Q e o F R N S N T →
      HYPlus Q e o F W T N ∧ HTPair Q e o F T N g ∧ HTPair Q e o F T T g ∧
      ∀ h V, HMEigen Q e o F R (HMCore Q e o F R T) h T V → IntrinsicSum Q k e b

theorem hz_mass (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (choose : HYChoose I X) (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (seed : HOSpace Q e o F R N)
    (nn : HTPair Q e o F N N e) (list : HYList Q e o S G k)
    (present : ∀ h, S h → ∃ U V, HMEigen Q e o F R (HMCore Q e o F R N) h U V) (account : HYAccount Q e o I F R N S G k b)
    (entries : ∀ h U V, HMEigen Q e o F R (HMCore Q e o F R N) h U V →
      ∃ Y Z s r, HWShare Q e o I F R N Y Z h s ∧
        IntrinsicSum Q r r s ∧ am_mul Q e o b r e) :
    HZMass Q e o I F R N S G k b := by
  have proj := hz_project w idx choose total seed list.1 list.2.1 present
  obtain ⟨_,W,m,g,l,whole,_,ww,wn,bm,mg,pg,bg,kl,test,eq,_⟩ := account
  refine ⟨proj,W,m,g,l,whole,ww,bm,mg,pg,bg,kl,test.trans eq,proj.1 N seed,?_⟩
  intro T cut
  obtain ⟨plus,tn,tt⟩ := hz_gap w idx choose seed nn list whole wn mg cut
  refine ⟨plus,tn,tt,?_⟩
  intro h V ev
  have old := (((proj.2.2 T cut).2.2.2.2 h T V).mp ev).1
  have unit := hz_single w idx cut tt old (entries h T V old)
  exact (ag_rows w am_refl (am_congr w bg unit am_refl am_refl) am_refl).mp kl

#print axioms hz_single
#print axioms HZMass
#print axioms hz_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
