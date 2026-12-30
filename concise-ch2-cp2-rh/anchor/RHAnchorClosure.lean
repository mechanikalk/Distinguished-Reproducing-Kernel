import RHAnchorCompare
import RHAnchorContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- At the original observation test the datum suffices both to
    exhibit an admissible mark and to identify every accepted pair. -/
theorem anchor_admit (h : Concise.ContactInput.datum Q) :
    (∃ e K L, ContactLevel Q e e ∧ Concise.ContactInput.observe Q e K L) ∧
    ∀ e K L, rax_solution Q e K L ↔
      ContactLevel Q e e ∧ Concise.ContactInput.observe Q e K L := by
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
  obtain ⟨_,_,units,tables,_⟩ := shear_selection h
  have admitted := (units e).mp ⟨K,L,s⟩
  refine ⟨⟨e,K,L,admitted,(hs_literal_solution.mp s).2⟩,?_⟩
  intro i U V
  constructor
  · intro sol
    exact ⟨(units i).mp ⟨U,V,sol⟩,(hs_literal_solution.mp sol).2⟩
  rintro ⟨loop,read⟩
  exact (tables i U V).mpr ⟨loop,(((shear_equation h).2 i loop).1 U V).mp read⟩

/-- The original formal datum is the only hypothesis. Keep from
    either observed face just which positions share an answer. The
    reconstructed presentation again satisfies the datum and gives
    exactly the original family of observations at all admissible units. -/
theorem anchor_selection (h : Concise.ContactInput.datum Q) :
    let accepted (i : X) (U V : X → X → X → Prop) :=
      ContactLevel Q i i ∧ Concise.ContactInput.observe Q i U V
    (∃ e K L, accepted e K L) ∧
    ∀ e K L, accepted e K L → ∀ E : X → X → X → X → Prop,
      ((∀ x y u v, E x y u v ↔ ∃ z, K x y z ∧ K u v z) ∨
       (∀ x y u v, E x y u v ↔ ∃ z, L x y z ∧ L u v z)) →
      let A := PatternContact E
      let T := ContactLevel A
      let step (x y p z : X) := ∃ a, ContactProduct T x y p a ∧ IntrinsicSum T p a z
      let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
      let B (x y p z : X) := (T x y ∧ Origin T z) ∨
        (¬ T x y ∧ ∃ b n, Origin T b ∧ IntrinsicSum T x n b ∧ C n y z p)
      hs_member K L (Concise.ContactInput.datum A ∧
        (∀ x y p z, ContactArea T x y p z ↔ C x y p z) ∧
        (∀ i, (∃ U V, accepted i U V) ↔ T i i) ∧
        (∀ i U V, accepted i U V ↔ T i i ∧
          (∀ x y z, U x y z ↔ C x y i z) ∧ (∀ x y z, V x y z ↔ B x y i z)) ∧
        (∀ i U V, accepted i U V ↔
          ContactLevel A i i ∧ Concise.ContactInput.observe A i U V)) := by
  intro accepted
  obtain ⟨start,admit⟩ := anchor_admit h
  refine ⟨start,?_⟩
  intro e K L obs E patterns A T step C B
  have s := (admit e K L).mpr obs
  have side : Equivalent A (Links K) ∨ Equivalent A (Links L) :=
    patterns.imp (anchor_detect (hs_face_of s).1) (anchor_detect (hs_face_of s).2)
  have back := (hs_input_faces s).mpr side
  obtain ⟨j,U,V,t,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨k,l⟩ := act_same_links s t
  have source := (hs_exact_decode t pin A (side.imp
    (fun a x y => (a x y).trans (k x y)) (fun b x y => (b x y).trans (l x y)))).2.2
  obtain ⟨area,_,units,tables,_⟩ := shear_selection source
  have same (i : X) (U V : X → X → X → Prop) : accepted i U V ↔ rax_solution A i U V :=
    (admit i U V).symm.trans (shear_shared s back i U V)
  exact (hs_member_rule s _).mp ⟨source,area,fun i =>
    (exists_congr fun U => exists_congr fun V => same i U V).trans (units i),
    fun i U V => (same i U V).trans (tables i U V),
    fun i U V => (same i U V).trans ((anchor_admit source).2 i U V)⟩

/-- One labelled cell with both answers is sufficient at every pair
    of positions, including poles. The two input relations may differ. -/
theorem anchor_unique (s : rax_solution Q e K L) (t : rax_solution R i U V)
    (patterns : (∀ x y u v, (∃ z, K x y z ∧ K u v z) ↔ ∃ z, U x y z ∧ U u v z) ∨
      (∀ x y u v, (∃ z, L x y z ∧ L u v z) ↔ ∃ z, V x y z ∧ V u v z))
    (ka : K x y a) (lb : L x y b) :
    ((U x y a ∧ V x y b) ↔ (∀ p q z, K p q z ↔ U p q z) ∧ (∀ p q z, L p q z ↔ V p q z)) ∧
    ((¬ Origin Q a ∧ U x y a) ∨ (¬ Origin Q b ∧ V x y b) →
      (∀ p q z, K p q z ↔ U p q z) ∧ (∀ p q z, L p q z ↔ V p q z)) := by
  have r := (hs_input_faces s).mpr ((anchor_rival s t).mp patterns)
  have v := (shear_shared r s i U V).mp t
  obtain ⟨whole,k,l,both⟩ := anchor_compare s v
  refine ⟨(both x y a b ka lb).trans whole,?_⟩
  rintro (⟨nonzero,u⟩|⟨nonzero,u⟩)
  · exact whole.mp (((k x y a ka).mp u).resolve_left nonzero)
  exact whole.mp (((l x y b lb).mp u).resolve_left nonzero)

#print axioms anchor_admit
#print axioms anchor_selection
#print axioms anchor_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
