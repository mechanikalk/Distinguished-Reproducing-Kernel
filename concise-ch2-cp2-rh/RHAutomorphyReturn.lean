import RHAutomorphyLaws
import RHCommonFactor
import RHChartExample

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The stabilizer is identified in the original units. The two motions
    in the last comparison need agree on just one pair and one magnitude. -/
def AutomorphyLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  TransportLaws Q e o K L ∧
  (∀ sign T, TableAction K T ↔ ∃ R, hs_defined Q e R ∧ hs_preserves Q e o sign R ∧
      ChartPart Q e o R o o ∧ Equivalent T (ChartPart Q e o R)) ∧
  (∀ sign R, hs_preserves Q e o sign R → hs_defined Q e R →
    (ChartPart Q e o R o o ↔ ∀ other, hs_preserves Q e o other R) ∧
    (TableAction K (ChartPart Q e o R) ↔ ∀ x, ∃ y, ChartPart Q e o R x y) ∧
    (TableAction K (ChartPart Q e o R) ↔ ChartPart Q e o R o o) ∧
    (TableAction K (ChartPart Q e o R) ↔
      ∃ i, NormAt Q e o i e ∧ (∀ x, ∃ y, ChartLift Q e o R x y i) ∧
        ∀ x y j, ChartLift Q e o R x y j → SameRow Q j i) ∧
    (TableAction K (ChartPart Q e o R) ↔ TableAction L (ChartPart Q e o R)) ∧
    ((∃ y i, ChartLift Q e o R o y i ∧ NormAt Q e o i e) ↔ ChartPart Q e o R o o) ∧
    ((∃ y a, ChartPart Q e o R o y ∧ K o o a ∧ K y y a) ↔ ChartPart Q e o R o o) ∧
    ((∃ y b, ChartPart Q e o R o y ∧ L o o b ∧ L y y b) ↔ ChartPart Q e o R o o)) ∧
  (∀ R, hs_preserves Q e o false R → hs_defined Q e R →
    (∀ x, rball Q e o x → ∃ u, ChartPart Q e o R x u) ∧
    ∀ x y i, ChartLift Q e o R x y i → (rball Q e o x ↔ rball Q e o y)) ∧
  (∀ x y, (∃ R, hs_defined Q e R ∧ hs_preserves Q e o true R ∧ ChartPart Q e o R x y) ∧
    (rball Q e o x → (rball Q e o y ↔
      ∃ R, hs_defined Q e R ∧ hs_preserves Q e o false R ∧ ChartPart Q e o R x y))) ∧
  (∃ x, rball Q e o x ∧ ¬ SameRow Q x o ∧ ∀ sign, ∃ R, hs_defined Q e R ∧
    hs_preserves Q e o sign R ∧ ChartPart Q e o R o x ∧
    (∃ y U, R (e,y) U ∧ SameRow Q U.1 o ∧ ¬ ∃ v, ChartPart Q e o R y v) ∧
    ¬ TableAction K (ChartPart Q e o R) ∧ ¬ TableAction L (ChartPart Q e o R)) ∧
  (∀ R S x y i j n, hs_preserves Q e o true R → hs_preserves Q e o false S →
    ChartLift Q e o R x y i → ChartLift Q e o S x y j →
    NormAt Q e o i n → NormAt Q e o j n →
    SameRow Q n e ∧ ∃ T, TableAction K T ∧ TableAction L T ∧ T x y) ∧
  ∀ x y, PairedMove Q e o x y ↔ ∃ T, TableAction K T ∧ TableAction L T ∧ T x y

theorem automorphy_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    AutomorphyLaws Q e o K L := by
  refine ⟨transport_laws w pin k' l',lift_table_iff w k' l',?_,?_,signed_orbit w,
    chart_example w k' l',fun _ _ _ _ _ _ _ => common_factor_action w k' l',
    fun _ _ => paired_move_iff w k' l'⟩
  · intro sign R law all
    obtain ⟨total,fixed,phase,partner⟩ := chart_action_iff w k' l' law all
    exact ⟨dual_stabilizer w law all,total,fixed,phase,partner,origin_unit w law all,origin_test w k' l' R⟩
  intro R law all
  exact ⟨fun _ => ball_lift_total w law all,fun _ _ _ => ball_lift_iff w law⟩

/-- The argument applies to any pair presenting the shared geometry. -/
theorem automorphy_shared (h : hs_shared Q e K L) :
    ∃ o, Origin Q o ∧ AutomorphyLaws Q e o K L ∧ hs_member K L (AutomorphyLaws Q e o K L) := by
  obtain ⟨sol,pin⟩ := hs_shared_recover h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have t := automorphy_laws w pin k' l'
  exact ⟨o,ra_origin w,t,(hs_member_rule sol _).mp t⟩

theorem automorphy_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ AutomorphyLaws Q e o K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧ AutomorphyLaws Q e o K L ∧
        ∀ a U V, hs_shared Q a U V →
          ∃ z, Origin Q z ∧ AutomorphyLaws Q a z U V ∧ hs_member U V (AutomorphyLaws Q a z U V)) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  have shared := hs_at_pair sol pin
  obtain ⟨o,ho,laws,_⟩ := automorphy_shared shared
  exact ⟨e,o,K,L,ho,shared,laws,(hs_member_rule sol _).mp
    ⟨h,laws,fun _ _ _ => automorphy_shared⟩⟩

theorem automorphy_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ AutomorphyLaws Q e o K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧ AutomorphyLaws Q e o K L ∧
        ∀ a U V, hs_shared Q a U V →
          ∃ z, Origin Q z ∧ AutomorphyLaws Q a z U V ∧ hs_member U V (AutomorphyLaws Q a z U V)) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,automorphy_from_datum h⟩

#print axioms AutomorphyLaws
#print axioms automorphy_laws
#print axioms automorphy_shared
#print axioms automorphy_from_datum
#print axioms automorphy_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
