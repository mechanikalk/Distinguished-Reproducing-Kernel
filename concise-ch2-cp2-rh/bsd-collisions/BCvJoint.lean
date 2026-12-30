import BCvTally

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


variable {j₁ j₂ j₃ j₄ j₅ j₆ j₇ : X}

/-- Split all seven scans at the same label before adding the next
    contributions. The second scan checks the first within each
    class. Only the six measured totals and the label count advance. -/
theorem bcv_joint (w : rw_marked Q e o f M D P)
    {Test : X → X → X → X → X → X → X → Prop}
    {F₁ F₂ F₃ F₄ F₅ F₆ F₇ : X → Prop} {R₁ R₂ R₃ R₄ R₅ R₆ R₇ : X → X → Prop}
    (hp : rc_count Q e o p)
    (l₁ : BCvLabel Q e o p p F₁ R₁) (l₂ : BCvLabel Q e o p p F₂ R₂)
    (l₃ : BCvLabel Q e o p p F₃ R₃) (l₄ : BCvLabel Q e o p p F₄ R₄)
    (l₅ : BCvLabel Q e o p m F₅ R₅) (l₆ : BCvLabel Q e o p m F₆ R₆)
    (l₇ : BCvLabel Q e o p m F₇ R₇)
    (zero : ∀ a b c d i j k, SameRow Q a o → SameRow Q b o → SameRow Q c o →
      SameRow Q d o → SameRow Q i o → SameRow Q j o → SameRow Q k o →
      Test a b c d i j k)
    (add : ∀ a b c d i j k x y z t l r s A B E F I J K,
      Test a b c d i j k → Test x y z t l r s →
      IntrinsicSum Q a x A → IntrinsicSum Q b y B → IntrinsicSum Q c z E →
      IntrinsicSum Q d t F → IntrinsicSum Q i l I → IntrinsicSum Q j r J →
      IntrinsicSum Q k s K → Test A B E F I J K)
    (each : ∀ t, rc_count Q e o t → Smaller Q e o t p →
      ∀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ : X → Prop,
      (∀ z, rc_count Q e o z → ¬ SameRow Q z o → Within Q e o z p → (C₁ z ↔ F₁ z ∧ R₁ z t)) →
      (∀ z, rc_count Q e o z → ¬ SameRow Q z o → Within Q e o z p → (C₂ z ↔ F₂ z ∧ R₂ z t)) →
      (∀ z, rc_count Q e o z → ¬ SameRow Q z o → Within Q e o z p → (C₃ z ↔ F₃ z ∧ R₃ z t)) →
      (∀ z, rc_count Q e o z → ¬ SameRow Q z o → Within Q e o z p → (C₄ z ↔ F₄ z ∧ R₄ z t)) →
      (∀ z, rc_count Q e o z → ¬ SameRow Q z o → Within Q e o z m → (C₅ z ↔ F₅ z ∧ R₅ z t)) →
      (∀ z, rc_count Q e o z → ¬ SameRow Q z o → Within Q e o z m → (C₆ z ↔ F₆ z ∧ R₆ z t)) →
      (∀ z, rc_count Q e o z → ¬ SameRow Q z o → Within Q e o z m → (C₇ z ↔ F₇ z ∧ R₇ z t)) →
      ∀ a b c d g h i j₁ j₂ j₃ j₄ j₅ j₆ j₇,
        CountRead Q e o C₁ p a j₁ → CountRead Q e o C₂ p b j₂ →
        CountRead Q e o C₃ p c j₃ → CountRead Q e o C₄ p d j₄ →
        CountRead Q e o C₅ m g j₅ → CountRead Q e o C₆ m h j₆ →
        CountRead Q e o C₇ m i j₇ → Test a c d g h i e)
    (ra : CountRead Q e o F₁ p a j₁) (rb : CountRead Q e o F₂ p b j₂)
    (rc : CountRead Q e o F₃ p c j₃) (rd : CountRead Q e o F₄ p d j₄)
    (rg : CountRead Q e o F₅ m g j₅) (rh : CountRead Q e o F₆ m h j₆)
    (ri : CountRead Q e o F₇ m i j₇) : Test a c d g h i p := by
  refine rc_induct hp (fun u => Within Q e o u p → ∀ C₁ C₂ C₃ C₄ C₅ C₆ C₇ : X → Prop,
    BCvPrefix Q e o u p F₁ R₁ C₁ → BCvPrefix Q e o u p F₂ R₂ C₂ →
    BCvPrefix Q e o u p F₃ R₃ C₃ → BCvPrefix Q e o u p F₄ R₄ C₄ →
    BCvPrefix Q e o u m F₅ R₅ C₅ → BCvPrefix Q e o u m F₆ R₆ C₆ →
    BCvPrefix Q e o u m F₇ R₇ C₇ →
    ∀ a b c d g h i j₁ j₂ j₃ j₄ j₅ j₆ j₇,
      CountRead Q e o C₁ p a j₁ → CountRead Q e o C₂ p b j₂ →
      CountRead Q e o C₃ p c j₃ → CountRead Q e o C₄ p d j₄ →
      CountRead Q e o C₅ m g j₅ → CountRead Q e o C₆ m h j₆ →
      CountRead Q e o C₇ m i j₇ → Test a c d g h i u)
    ?_ ?_ (bo_inside w) F₁ F₂ F₃ F₄ F₅ F₆ F₇
    (bcv_tally_full l₁) (bcv_tally_full l₂) (bcv_tally_full l₃) (bcv_tally_full l₄)
    (bcv_tally_full l₅) (bcv_tally_full l₆) (bcv_tally_full l₇)
    a b c d g h i j₁ j₂ j₃ j₄ j₅ j₆ j₇ ra rb rc rd rg rh ri
  · intro u uo _ _ _ _ _ _ _ _ ha _ hc hd hg hh hi
      a _ c d g h i _ _ _ _ _ _ _ va _ vc vd vg vh vi
    exact zero a c d g h i u (bcv_tally_empty w uo ha va) (bcv_tally_empty w uo hc vc)
      (bcv_tally_empty w uo hd vd) (bcv_tally_empty w uo hg vg)
      (bcv_tally_empty w uo hh vh) (bcv_tally_empty w uo hi vi) uo
  intro t u ht prev tu up C₁ C₂ C₃ C₄ C₅ C₆ C₇ ha hb hc hd hg hh hi
    a b c d g h i _ _ _ _ _ _ _ va vb vc vd vg vh vi
  obtain ⟨V₁,W₁,a₁,a₂,_,_,p₁,e₁,r₁,s₁,ax⟩ := bcv_tally_split w l₁ ht tu ha va
  obtain ⟨V₂,W₂,b₁,b₂,_,_,p₂,e₂,r₂,s₂,_⟩ := bcv_tally_split w l₂ ht tu hb vb
  obtain ⟨V₃,W₃,c₁,c₂,_,_,p₃,e₃,r₃,s₃,cy⟩ := bcv_tally_split w l₃ ht tu hc vc
  obtain ⟨V₄,W₄,d₁,d₂,_,_,p₄,e₄,r₄,s₄,dz⟩ := bcv_tally_split w l₄ ht tu hd vd
  obtain ⟨V₅,W₅,g₁,g₂,_,_,p₅,e₅,r₅,s₅,gl⟩ := bcv_tally_split w l₅ ht tu hg vg
  obtain ⟨V₆,W₆,h₁,h₂,_,_,p₆,e₆,r₆,s₆,hr⟩ := bcv_tally_split w l₆ ht tu hh vh
  obtain ⟨V₇,W₇,i₁,i₂,_,_,p₇,e₇,r₇,s₇,is'⟩ := bcv_tally_split w l₇ ht tu hi vi
  have old := prev (within_trans w ⟨e,count_one w,tu⟩ up)
    V₁ V₂ V₃ V₄ V₅ V₆ V₇ p₁ p₂ p₃ p₄ p₅ p₆ p₇
    a₁ b₁ c₁ d₁ g₁ h₁ i₁ _ _ _ _ _ _ _ r₁ r₂ r₃ r₄ r₅ r₆ r₇
  have last := each t ht (bh_up w ⟨e,count_one w,am_one_live w,tu⟩ up)
    W₁ W₂ W₃ W₄ W₅ W₆ W₇ e₁ e₂ e₃ e₄ e₅ e₆ e₇
    a₂ b₂ c₂ d₂ g₂ h₂ i₂ _ _ _ _ _ _ _ s₁ s₂ s₃ s₄ s₅ s₆ s₇
  exact add a₁ c₁ d₁ g₁ h₁ i₁ t a₂ c₂ d₂ g₂ h₂ i₂ e a c d g h i u
    old last ax cy dz gl hr is' tu

#print axioms bcv_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
