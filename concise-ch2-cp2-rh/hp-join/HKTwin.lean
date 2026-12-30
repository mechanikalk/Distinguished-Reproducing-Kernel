import HKAppend

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {S₀ : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}

/-- Compare only tests with blank outer endpoints. There is no
    restriction at the midpoint of a test. -/
def HKClosed (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (d : X)
    {α : Type} (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (φ ρ : α → X) (C : X → X → X → Prop) : Prop :=
  ∀ t, C o o t ↔ ∃ ψ σ, R ψ σ ∧ HKSum Q e o K L d F φ ρ ψ σ t

/-- A common graph for the doubled string. Match the midpoint and
    all test values before any stationarity or trace question. -/
def HKMatch (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (d : X)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (R : (α → X) → (α → X) → Prop)
    (T : X → X → (X → X → X → Prop) → Prop) : Prop :=
  (∀ φ ρ, R φ ρ → HKAxis Q e I φ → ∃ x C E, SameRow Q (φ ι) x ∧ Aligned Q e x ∧
    T o x C ∧ T x o E ∧ HKClosed Q e o K L d F R φ ρ (JoinForm Q C E)) ∧
  (∀ x y C E, Aligned Q e x → SameRow Q y o → T o x C → T x y E →
    ∃ φ ρ, R φ ρ ∧ HKAxis Q e I φ ∧ SameRow Q (φ ι) x ∧
      HKClosed Q e o K L d F R φ ρ (JoinForm Q C E))

theorem hk_twin (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (cover : HKCover I I ι ι S₀) (split : HKSplit Q ι ι F F H)
    (fit : HKFit Q e o K L d I F A T) :
    HKMatch Q e o K L d S₀ H (HKRight ι ι) (HKJoin ι ι A A o o) T := by
  have head := ready.2.2.1
  constructor
  · rintro Φ Ρ ⟨μ,a,b⟩ axis
    obtain ⟨low,high⟩ := (hk_axis cover).mp axis
    have atμ := (head _ _ _ _ b).1
    obtain ⟨C,first,c⟩ := fit.1 _ _ _ _ a low
    obtain ⟨E,last,g⟩ := fit.1 _ _ _ _ b high
    exact ⟨μ,C,E,atμ,hk_aligned w (high _ ready.2.1) atμ,first,last,
      hk_glue (Φ:=Φ) (Ρ:=Ρ) split c g o o⟩
  intro x y C E ax yo first last
  obtain ⟨φ,ρ,a,low,c⟩ := fit.2 _ _ _ (am_null w) first
  obtain ⟨ψ,σ,b,high,g⟩ := fit.2 _ _ _ ax last
  obtain ⟨mid,move⟩ := head _ _ _ _ b
  exact ⟨HKPut φ ψ,HKPut ρ σ,⟨x,a,move o yo⟩,(hk_axis cover).mpr ⟨low,high⟩,mid,
    hk_glue (Φ:=HKPut φ ψ) (Ρ:=HKPut ρ σ) split c g o o⟩

/-- The same assembled graph gives the observable action and the
    representation of the forms at every displacement. -/
theorem hk_assemble (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (word : HKWord Q e o K L i q W) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι κ : α)
      (A : X → X → (α → X) → (α → X) → Prop),
      HKReady Q e o I F ι A ∧ I κ ∧ ¬ ι = κ ∧ HKLaw Q e o I F (A o o) ∧
      ∀ d z, am_mul Q e o d d z → HKMatch Q e o K L d I F κ (A o o) (W d) := by
  obtain ⟨α,I,F,j,A,ready,fit⟩ := hk_segment w k' l' word
  obtain ⟨S,H,sum,cover,split⟩ := hk_index w ready.1 ready.1 ready.2.1 ready.2.1
  have both := hk_ready_join w ready ready sum cover split
  refine ⟨_,S,H,HKLeft j j,HKRight j j,HKJoin j j A A,both,(cover _).mpr (.inr ⟨j,ready.2.1,rfl⟩),
    ?_,hk_law w both,fun _ _ dd => hk_twin w ready cover split (fit _ _ dd)⟩
  have test : ∀ x y : (X → X → X) × α × α, x = y → SameRow Q (x.1 e o) (y.1 e o) := by
    intro x y eq
    cases eq
    exact am_refl
  exact fun eq => am_one_live w (test _ _ eq)

#print axioms HKClosed
#print axioms HKMatch
#print axioms hk_twin
#print axioms hk_assemble
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
