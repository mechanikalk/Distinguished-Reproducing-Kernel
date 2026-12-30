import HNChart
import HNAdvance
import HNClosure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p : X}
variable {α β : Type} {I : α → Prop} {J : β → Prop} {ι : α} {κ : β}
variable {I₀ : ((X → X → X) × α × β) → Prop}
variable {A A₁ : X → X → (α → X) → (α → X) → Prop}
variable {B B₁' : X → X → (β → X) → (β → X) → Prop}
variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {Γ Ξ : α → γ → X → Prop} {V₀ Y₀ Z₀ : γ → X → Prop}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}

/-- A chart gives a run. Every closed family containing the initial
    position and discrepancy contains both final readings and the
    position at each place in the chart. -/
def HNReach (Q : X → X → Prop) (e o : X) {α γ : Type}
    (I : α → Prop) (ι : α) (Λ : γ → Prop) (δ : γ → γ)
    (A C : X → X → (α → X) → (α → X) → Prop)
    (L : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop) : Prop :=
  ∀ Γ Ξ H Y J, HNChart Q e o I Λ δ A C Γ Ξ H Y J →
    L (Γ ι) H Y J ∧ ∀ 𝒞, HNClosed Q e o Λ δ 𝒞 → 𝒞 (Γ ι) → 𝒞 H →
      𝒞 Y ∧ 𝒞 J ∧ ∀ i, I i → 𝒞 (Γ i)

theorem hn_reach_cell (w : rw_marked Q e o f M D P)
    (step : ∀ j, Λ j → Λ (δ j)) (rp : Aligned Q e p) (np : ¬ SameRow Q p o) :
    HNReach Q e o (fun j => False ∨ j = e) e Λ δ (HKCell Q e o p) (HNCell Q e o p)
      (HNMove Q e o Λ δ p) := by
  intro Γ Ξ H Y J chart
  have move := hn_chart_cell w chart
  refine ⟨move,?_⟩
  intro 𝒞 closed start incoming
  obtain ⟨last,out⟩ := hn_advance_move w step rp np closed move start incoming
  refine ⟨last,out,?_⟩
  rintro i (bad | rfl)
  · exact bad.elim
  exact start

/-- The two readings reached at the join are the initial data for
    the second run. The cover accounts for every place on either side. -/
theorem hn_reach_join (w : rw_marked Q e o f M D P)
    (cover : HKCover I J ι κ I₀) (head : HKHead Q κ B) (hκ : J κ)
    (ports : HNPorts Q e o I ι A₁)
    (one : HNReach Q e o I ι Λ δ A A₁ L₀) (two : HNReach Q e o J κ Λ δ B B₁' L₁) :
    HNReach Q e o I₀ (HKLeft κ ι) Λ δ (HKJoin ι κ A B) (HKJoin ι κ A₁ B₁')
      (HNThen L₀ L₁) := by
  intro Γ Ξ H Y Z chart
  obtain ⟨G,first,second⟩ := hn_chart_split w cover head hκ ports chart
  obtain ⟨left,advance⟩ := one _ _ _ _ _ first
  obtain ⟨right,finish⟩ := two _ _ _ _ _ second
  refine ⟨⟨Γ (HKRight ι κ),G,left,right⟩,?_⟩
  intro 𝒞 closed start incoming
  obtain ⟨middle,g,low⟩ := advance 𝒞 closed start incoming
  obtain ⟨last,out,high⟩ := finish 𝒞 closed middle g
  refine ⟨last,out,?_⟩
  intro j hj
  rcases (cover j).mp hj with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact low i hi
  exact high i hi

/-- The incoming discrepancy of a run with blank ends already belongs
    to the closed family of such returns. Every position belongs to the
    same family by propagation through the chart. -/
theorem hn_reach_end (w : rw_marked Q e o f M D P) (step : ∀ j, Λ j → Λ (δ j))
    (law : HNLaw Q e o δ L₀) (reach : HNReach Q e o I ι Λ δ A A₁ L₀)
    (chart : HNChart Q e o I Λ δ A A₁ Γ Ξ V₀ Y₀ Z₀)
    (start : HNZero Q o Λ (Γ ι)) (finish : HNZero Q o Λ Y₀) :
    ∀ i, I i → HNEnd Q o Λ L₀ (Γ i) := by
  obtain ⟨run,advance⟩ := reach _ _ _ _ _ chart
  have closed := hn_end_closed w step law
  have incoming : HNEnd Q o Λ L₀ V₀ := by
    refine ⟨_,_,_,_,run,start,finish,?_⟩
    intro l hl a b va vb
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,head,_⟩ := chart.2.2.2.2 l hl
    exact hn_gap_same w (head a va) (head b vb) am_refl am_refl
  exact (advance _ closed (closed.1 _ start) incoming).2.2

#print axioms HNReach
#print axioms hn_reach_cell
#print axioms hn_reach_join
#print axioms hn_reach_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
