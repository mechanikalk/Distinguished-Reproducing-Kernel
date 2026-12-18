import RHChartInvariants
import RHChartUnit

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

/-- The same frame works for every signed motion and every labelled
    closed word. Transport laws on the ball require only source membership. -/
def TransportLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ sign R S, hs_preserves Q e o sign R → hs_defined Q e R →
    hs_preserves Q e o sign S → hs_defined Q e S →
    ∀ x y z i j k, ChartLift Q e o R x y i → ChartLift Q e o S y z j →
      (ChartLift Q e o (Chain R S) x z k ↔ am_mul Q e o i j k)) ∧
  (∀ sign R, hs_preserves Q e o sign R → ∀ x y u v i j,
    ChartLift Q e o R x u i → ChartLift Q e o R y v j →
    CarriesEntry Q e o (fun a b => hs_pair Q e o sign e a e b)
      (fun a b => hs_pair Q e o sign e a e b) x y u v i j ∧
    (∀ q t, hs_read Q e o sign e x e y q t ↔ hs_read Q e o sign e u e v q t) ∧
    (∀ G : X → X → Prop, ∀ z, (∃ q t, hs_read Q e o sign e x e y q t ∧ G q z) ↔
      ∃ q t, hs_read Q e o sign e u e v q t ∧ G q z)) ∧
  (∀ R, hs_preserves Q e o true R → ∀ x y u v i j,
    ChartLift Q e o R x u i → ChartLift Q e o R y v j →
    EndpointWeights Q e o (fun a b => hs_pair Q e o true e a e b)
      (fun a b => hs_pair Q e o true e a e b) x y u v i j ∧ CubicCovariance Q e o K x y u v i j) ∧
  (∀ R, hs_preserves Q e o false R → ∀ x y u v i j,
    ChartLift Q e o R x u i → ChartLift Q e o R y v j → rball Q e o x → rball Q e o y →
    EndpointWeights Q e o (InverseEntry Q e o) (InverseEntry Q e o) u v x y i j ∧
      CubicCovariance Q e o L u v x y i j) ∧
  (∀ sign R, hs_preserves Q e o sign R → ∀ a b c d x y u v r,
    ChartPart Q e o R a x → ChartPart Q e o R b y → ChartPart Q e o R c u → ChartPart Q e o R d v →
    (GramCross Q e o sign (e,a) (e,b) (e,c) (e,d) r ↔
     GramCross Q e o sign (e,x) (e,y) (e,u) (e,v) r)) ∧
  ∀ (ι : Type) (α : ι) H (Y Z : ι → X) R, EdgeWord Q e o α α H →
    (∀ j, ChartPart Q e o R (Y j) (Z j)) → ∀ x,
    (∀ sign, hs_preserves Q e o sign R →
      (CycleProduct Q e o sign (fun i => (e,Y i)) H x ↔ CycleProduct Q e o sign (fun i => (e,Z i)) H x)) ∧
    (hs_preserves Q e o true R →
      (H (fun i j => Amplitude Q e o K (Y i) (Y j)) x ↔ H (fun i j => Amplitude Q e o K (Z i) (Z j)) x) ∧
      ∀ k, rc_count Q e o k →
        (H (fun i j => Amplitude Q e o (WeightAt Q e o (fun a b => hs_pair Q e o true e a e b) k)
          (Y i) (Y j)) x ↔
         H (fun i j => Amplitude Q e o (WeightAt Q e o (fun a b => hs_pair Q e o true e a e b) k)
          (Z i) (Z j)) x)) ∧
    (hs_preserves Q e o false R → (∀ i, rball Q e o (Y i)) →
      (H (fun i j => Amplitude Q e o L (Y i) (Y j)) x ↔ H (fun i j => Amplitude Q e o L (Z i) (Z j)) x) ∧
      ∀ k, rc_count Q e o k →
        (H (fun i j => Amplitude Q e o (WeightAt Q e o (InverseEntry Q e o) k) (Y i) (Y j)) x ↔
         H (fun i j => Amplitude Q e o (WeightAt Q e o (InverseEntry Q e o) k) (Z i) (Z j)) x))

theorem transport_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : TransportLaws Q e o K L := by
  refine ⟨fun _ _ _ law all other full _ _ _ _ _ _ => lift_cocycle_iff w law all other full,
    ?_,fun _ law _ _ _ _ _ _ => chart_compact w pin k' law,
    fun _ law _ _ _ _ _ _ => chart_partner w pin l' law,
    fun _ _ law _ _ _ _ _ _ _ _ _ => chart_cross w law,?_⟩
  · intro sign R law x y u v i j first second
    refine ⟨chart_entry w law first second,?_⟩
    obtain ⟨ni,U,h,s⟩ := first
    obtain ⟨nj,V,g,t⟩ := second
    exact ⟨fun _ _ => automorphy_read w law h g ni nj s t,automorphy_substitution w law h g ni nj s t⟩
  intro ι α H Y Z R path move x
  have eq := chart_kernel_word (x:=x) w pin k' l' path move
  exact ⟨fun _ law => chart_cycle w pin law path move,
    fun law => ⟨eq.1 law,fun _ => chart_plus_word w pin law path move⟩,
    fun law ball => ⟨eq.2 law ball,fun _ => chart_minus_word w pin law path move ball⟩⟩

#print axioms TransportLaws
#print axioms transport_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
