import HTReturn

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

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

variable {A B C E G J N P' S : X × (α → X)}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- No direction missed by all the original tables detects this table. -/
def HOSeen (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (T : (α → X) → Prop) (A : X × (α → X)) : Prop :=
  Aligned Q e A.1 ∧ ∀ B : X × (α → X), Aligned Q e B.1 →
    (∀ φ, T φ → ∀ t, HTRead Q e o F B (e,φ) t → SameRow Q t o) →
      ∀ t, HTRead Q e o F B A t → SameRow Q t o

def HOSpace (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (U : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOSeen Q e o F (fun φ => ∃ ρ, R φ ρ) U.1 ∧
  HOSeen Q e o F (fun ρ => ∃ φ, R φ ρ) U.2

/-- Restrict both ends of the previous relation to the observable slots. -/
def HOAction (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOSpace Q e o F R U ∧ HOSpace Q e o F R V ∧ HTAction Q e o F R U V

def HOTest (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop)
    (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  HOSpace Q e o F R U ∧ HOSpace Q e o F R V ∧
    ∀ W Y, HOAction Q e o F R W Y → ∀ a b,
      HTPair Q e o F V W a → HTPair Q e o F U Y b → SameRow Q a b

theorem ho_valid (space : HOSpace Q e o F R U) : HTValid Q e U :=
  ⟨space.1.1,space.2.1⟩

/-- Every multiple of an original table passes, including a blank multiple. -/
theorem ho_source (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    {T : (α → X) → Prop} (mem : T φ) (ra : Aligned Q e a) :
    HOSeen Q e o F T (a,φ) := by
  refine ⟨ra,?_⟩
  intro B rb miss t read
  obtain ⟨m,bx⟩ := ht_read_total (A:=B) (B:=(e,φ)) w idx rb am_unit
  obtain ⟨n,xb⟩ := ht_read_total (A:=(e,φ)) (B:=B) w idx am_unit rb
  have no := (aq_star_zero w (ht_read_star w idx bx xb)).mpr (miss φ mem m bx)
  have ax := ht_read_scale w (am_one_right w ra) xb
    (am_move w (am_zero_right w ra) am_refl (am_rev no) am_refl)
  exact (aq_star_zero w (ht_read_star w idx ax read)).mpr am_refl

/-- An original lift survives at either sign and at zero. -/
theorem ho_retain (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (mem : R φ ρ) (ev : HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ))) :
    HOAction Q e o F R ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) := by
  have back := ev.1.2
  exact ⟨⟨ho_source w idx ⟨ρ,mem⟩ am_unit,ho_source w idx ⟨φ,mem⟩ back.1⟩,
    ⟨ho_source w idx ⟨ρ,mem⟩ back.2.1,ho_source w idx ⟨φ,mem⟩ am_unit⟩,ev.1⟩

#print axioms HOSeen
#print axioms HOSpace
#print axioms HOAction
#print axioms HOTest
#print axioms ho_valid
#print axioms ho_source
#print axioms ho_retain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
