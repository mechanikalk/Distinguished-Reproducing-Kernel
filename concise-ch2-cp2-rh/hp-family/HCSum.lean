import HCRead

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

/-- Ask whether U misses the perpendicular part inside the old family. -/
def HCSpan (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (S : X → Prop) (U : (X × (α → X)) × (X × (α → X))) : Prop :=
  HMCore Q e o F R N U ∧ ∀ Y, HMCore Q e o F R N Y → HZQuiet Q e o F R N S Y →
    ∀ t, HTPair Q e o F U Y t → SameRow Q t o

def HCTerm (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (D₀ : X → X → Prop)
    (Y : (X × (α → X)) × (X × (α → X))) (h t : X) : Prop :=
  ∃ x B, D₀ h x ∧ HBLine Q e o F R N h B x ∧ HTPair Q e o F B Y t

/-- One actual column must give the total against every test. -/
def HCSum (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X))) (G : (X → X → Prop) → X → Prop)
    (D₀ : X → X → Prop) (U : (X × (α → X)) × (X × (α → X))) : Prop :=
  HMCore Q e o F R N U ∧ ∀ Y, HTValid Q e Y →
    ∃ t, G (HCTerm Q e o F R N D₀ Y) t ∧ HTPair Q e o F U Y t

theorem hc_add (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) (choose : HYChoose I X) (seed : HOSpace Q e o F R N)
    (sum : IndexSum Q o S G)
    (each : ∀ h, S h → ∃ x B, D₀ h x ∧ HBLine Q e o F R N h B x) :
    ∃ U, HCSum Q e o F R N G D₀ U := by
  refine sum (fun S G => (∀ h, S h → ∃ x B, D₀ h x ∧ HBLine Q e o F R N h B x) →
    ∃ U, HCSum Q e o F R N G D₀ U) ?_ ?_ each
  · intro _
    obtain ⟨W,empty,_,_⟩ := hy_empty w idx seed
    refine ⟨W,empty.1,?_⟩
    intro Y ry
    obtain ⟨_,wy⟩ := ht_pair_total w idx (ho_valid empty.1.1) ry
    exact ⟨o,rfl,hw_rows w wy ((empty.2 Y ry).2 _ o wy rfl)⟩
  intro S G h ih _ all
  obtain ⟨U,old⟩ := ih (fun _ sg => all _ (.inl sg))
  obtain ⟨x,B,dx,line⟩ := all h (.inr rfl)
  obtain ⟨V,cv,plus⟩ := hy_add w idx choose old.1 line.1
  refine ⟨V,cv,?_⟩
  intro Y ry
  obtain ⟨u,lower,uy⟩ := old.2 Y ry
  obtain ⟨b,by'⟩ := ht_pair_total w idx (ho_valid line.1.1) ry
  obtain ⟨v,vy⟩ := ht_pair_total w idx (ho_valid cv.1) ry
  exact ⟨v,⟨u,b,lower,⟨x,B,dx,line,by'⟩,plus _ ry _ _ _ uy by' vy⟩,vy⟩

/-- Agreement as weighted slots extends the proportionality to tests
    outside the midpoint family, even when the observer is zero. -/
theorem hc_scale (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V) (line : HBLine Q e o F R N h B x) :
    ∃ a, ∀ Y, HTValid Q e Y → HMRead Q e o F a U B Y := by
  have ru := ho_valid ev.1.1.1
  have rb := ho_valid line.1.1
  obtain ⟨a,test⟩ := ha_force w idx seed ev line.2.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru (ho_valid seed)
  have ra := ad_axis w (test _ (hm_seed_core seed) _ _ un line.2.2)
  obtain ⟨b,ab,_⟩ := am_total w ra U.1.1
  obtain ⟨c,ac,_⟩ := am_total w ra U.2.1
  have same := hm_scaled w idx ru rb (test _ ev.1.1) (test _ line.1) ab ac
  have valid : HTValid Q e ((b,U.1.2),(c,U.2.2)) :=
    ⟨am_closed w ab ru.1,am_closed w ac ru.2⟩
  refine ⟨a,?_⟩
  intro Y ry u v uy by'
  obtain ⟨_,zy⟩ := ht_pair_total w idx valid ry
  exact am_move w (hk_scale w idx ab ac uy zy) am_refl am_refl
    (am_rev (hk_pair_change w idx same by' zy))

theorem hc_silent (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (whole : HCSum Q e o F R N G D₀ U)
    (cy : HOSpace Q e o F R Y) (quiet : HZQuiet Q e o F R N S Y)
    (uy : HTPair Q e o F U Y t) : SameRow Q t o := by
  obtain ⟨idx,_,seed,_,sum,_,present⟩ := one
  have ry := ho_valid cy
  obtain ⟨m,terms,uy'⟩ := whole.2 Y ry
  refine am_trans (hm_pair_single w idx uy uy') ?_
  refine sum (fun S G => (∀ h, S h → ∃ U V, HMEigen Q e o F R (HMCore Q e o F R N) h U V) →
    HZQuiet Q e o F R N S Y → ∀ m, G (HCTerm Q e o F R N D₀ Y) m → SameRow Q m o)
    ?_ ?_ present quiet m terms
  · rintro _ _ _ rfl
    exact am_refl
  rintro S G h ih _ all off m ⟨_,_,old,⟨_,_,_,line,by'⟩,last⟩
  obtain ⟨A₀,A₁,ev⟩ := all h (.inr rfl)
  have ra := ho_valid ev.1.1.1
  obtain ⟨_,ya⟩ := ht_pair_total w idx ry ra
  obtain ⟨_,ay⟩ := ht_pair_total w idx ra ry
  obtain ⟨_,scale⟩ := hc_scale w idx seed ev line
  have zero := (aq_star_zero w (ht_pair_star w idx ya ay)).mpr (off h (.inr rfl) _ _ ev _ ya)
  have blank := (am_zero w (scale Y ry _ _ ay by')).mpr (.inr zero)
  exact am_trans (am_rev ((rc_add_zero w blank).mp last))
    (ih (fun _ sg => all _ (.inl sg)) (fun _ sg => off _ (.inl sg)) _ old)

theorem hc_span (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (whole : HCSum Q e o F R N G D₀ U) : HCSpan Q e o F R N S U := by
  exact ⟨whole.1,fun _ cy quiet _ uy => hc_silent w one whole cy.1 quiet uy⟩

theorem hc_hit (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (whole : HCSum Q e o F R N G D₀ U)
    (single : ∀ h, S h → ∀ x y, D₀ h x → D₀ h y → SameRow Q x y)
    (sh : S h) (dx : D₀ h x) (rx : Aligned Q e x) : HCAt Q e o F R N U h x := by
  obtain ⟨idx,_,seed,_,sum,sep,present⟩ := one
  obtain ⟨A₀,A₁,ev⟩ := present h sh
  obtain ⟨B,cb,sig,bn⟩ := ha_find w idx seed ev rx
  refine ⟨B,⟨cb,sig,bn⟩,?_⟩
  intro Y y line b u by' uy
  obtain ⟨_,terms,pair⟩ := whole.2 Y (ho_valid line.1.1)
  refine am_rev (am_trans (hm_pair_single w idx uy pair) (hy_pick w sum sh terms ?_ ?_))
  · rintro _ ⟨_,_,other,member,cy⟩
    exact hk_pair_change w idx (hb_unique w idx seed ev member ⟨cb,sig,bn⟩
      (single h sh _ _ other dx)) cy by'
  rintro g sg ne _ ⟨_,_,_,member,cy⟩
  obtain ⟨_,_,old⟩ := present g sg
  exact hc_off w idx seed old ev (fun gh => ne (sep g h sg sh gh)) member line cy

theorem hc_build (w : rw_marked Q e o f M D P) (one : HCFrame Q e o I F R N S G)
    (each : ∀ h, S h → ∃ x, D₀ h x ∧ Aligned Q e x)
    (single : ∀ h, S h → ∀ x y, D₀ h x → D₀ h y → SameRow Q x y) :
    ∃ U, HCSpan Q e o F R N S U ∧ HCSum Q e o F R N G D₀ U ∧
      ∀ h, S h → ∀ x, D₀ h x → Aligned Q e x → HCAt Q e o F R N U h x := by
  have all : ∀ h, S h → ∃ x B, D₀ h x ∧ HBLine Q e o F R N h B x := by
    intro h sh
    obtain ⟨_,_,ev⟩ := one.2.2.2.2.2.2 h sh
    obtain ⟨x,dx,rx⟩ := each h sh
    obtain ⟨B,line⟩ := (hb_action w one.1 one.2.2.2.1 one.2.2.1 ev).1 x rx
    exact ⟨x,B,dx,line⟩
  obtain ⟨U,whole⟩ := hc_add w one.1 one.2.1 one.2.2.1 one.2.2.2.2.1 all
  exact ⟨U,hc_span w one whole,whole,fun _ sh _ => hc_hit w one whole single sh⟩

#print axioms HCSpan
#print axioms HCTerm
#print axioms HCSum
#print axioms hc_add
#print axioms hc_scale
#print axioms hc_silent
#print axioms hc_span
#print axioms hc_hit
#print axioms hc_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
