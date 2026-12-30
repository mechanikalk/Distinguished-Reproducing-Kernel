import RHReversalLaws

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

/-- A word is evaluated at any edge labelling on the same vertex set.
    Its endpoints and product graph are generated together. -/
def SnocEdge (Q : X → X → Prop) (e o : X) {ι : Type}
    (F : (ι → ι → X → Prop) → X → Prop) (β γ : ι) (U : ι → ι → X → Prop) (z : X) :=
  ∃ x y, F U x ∧ U β γ y ∧ am_mul Q e o x y z

def EdgeWord (Q : X → X → Prop) (e o : X) {ι : Type}
    (α β : ι) (F : (ι → ι → X → Prop) → X → Prop) :=
  ∀ S : ι → ι → ((ι → ι → X → Prop) → X → Prop) → Prop,
    (∀ a b, S a b (fun U => U a b)) →
    (∀ a b c g, S a b g → S a c (SnocEdge Q e o g b c)) → S α β F

theorem word_edge : EdgeWord Q e o α β (fun U => U α β) :=
  fun _ start _ => start α β

theorem word_snoc (path : EdgeWord Q e o α β F) :
    EdgeWord Q e o α γ (SnocEdge Q e o F β γ) :=
  fun S start step => step α β γ F (path S start step)

/-- Every edge of the word can be replaced, without a global function
    picking witnesses. The last argument tracks a relation on products. -/
theorem word_map (path : EdgeWord Q e o α β F)
    (T : ι → ι → X → X → Prop)
    (one : ∀ i j a, U i j a → ∃ b, V i j b ∧ T i j a b)
    (step : ∀ i j k a b c d u, T i j a b → T j k c d → am_mul Q e o a c u →
      ∃ v, am_mul Q e o b d v ∧ T i k u v)
    (h : F U x) : ∃ y, F V y ∧ T α β x y := by
  refine path (fun i j W => ∀ x, W U x → ∃ y, W V y ∧ T i j x y)
    one ?_ x h
  rintro i j k W ih u ⟨a,c,ha,hc,ac⟩
  obtain ⟨b,hb,ab⟩ := ih a ha
  obtain ⟨d,hd,cd⟩ := one j k c hc
  obtain ⟨v,bd,uv⟩ := step i j k a b c d u ab cd ac
  exact ⟨v,⟨b,d,hb,hd,bd⟩,uv⟩

theorem word_lift (w : rw_marked Q e o f M D P)
    (path : EdgeWord Q e o α β F)
    (one : ∀ i j a, U i j a → ∃ b, V i j b ∧ Aligned Q e b) (h : F U x) :
    ∃ y, F V y ∧ Aligned Q e y := by
  refine word_map path (fun _ _ _ y => Aligned Q e y) one ?_ h
  intro _ _ _ _ b _ d _ rb rd _
  obtain ⟨v,bd,_⟩ := am_total w rb d
  exact ⟨v,bd,am_closed w bd rd⟩

theorem word_product (path : EdgeWord Q e o α β F)
    (S : X → Prop) (one : ∀ i j a, U i j a → S a)
    (step : ∀ a b c, S a → S b → am_mul Q e o a b c → S c)
    (h : F U x) : S x := by
  refine path (fun _ _ W => ∀ a, W U a → S a) one ?_ x h
  rintro _ j k W ih c ⟨a,b,ha,hb,ab⟩
  exact step a b c (ih _ ha) (one j k _ hb) ab

theorem word_compare (path : EdgeWord Q e o α β F)
    (T : ι → ι → X → X → Prop)
    (one : ∀ i j a b, U i j a → V i j b → T i j a b)
    (step : ∀ i j k a b c d u v, T i j a b → T j k c d →
      am_mul Q e o a c u → am_mul Q e o b d v → T i k u v)
    (h : F U x) (g : F V y) : T α β x y := by
  refine path (fun i j W => ∀ a b, W U a → W V b → T i j a b) one ?_ x y h g
  rintro i j k W ih u v ⟨a,c,ha,hc,ac⟩ ⟨b,d,hb,hd,bd⟩
  exact step i j k a b c d u v (ih a b ha hb) (one j k c d hc hd) ac bd

/-- The same sequence of edges supports pointwise multiplication. -/
theorem word_zip (w : rw_marked Q e o f M D P) (path : EdgeWord Q e o α β F)
    (one : ∀ i j a b, U i j a → V i j b →
      Aligned Q e a ∧ Aligned Q e b ∧ ∃ c, am_mul Q e o a b c ∧ Z i j c)
    (h : F U x) (g : F V y) :
    Aligned Q e x ∧ Aligned Q e y ∧ ∃ z, am_mul Q e o x y z ∧ F Z z := by
  refine path (fun _ _ W => ∀ a b, W U a → W V b →
    Aligned Q e a ∧ Aligned Q e b ∧ ∃ c, am_mul Q e o a b c ∧ W Z c) one ?_ x y h g
  rintro i j k W ih u v ⟨a,c,ha,hc,ac⟩ ⟨b,d,hb,hd,bd⟩
  obtain ⟨ra,rb,s,ab,hs⟩ := ih a b ha hb
  obtain ⟨rc,rd,t,cd,ht⟩ := one j k c d hc hd
  have ru := am_closed w ac rc
  have rv := am_closed w bd rd
  obtain ⟨z,uv,_⟩ := am_total w ru v
  exact ⟨ru,rv,z,uv,s,t,hs,ht,aq_quad w ac bd ab cd uv⟩

#print axioms SnocEdge
#print axioms EdgeWord
#print axioms word_edge
#print axioms word_snoc
#print axioms word_map
#print axioms word_lift
#print axioms word_product
#print axioms word_compare
#print axioms word_zip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
