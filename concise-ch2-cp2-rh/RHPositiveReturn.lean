import RHBandReturn
import RHSelfAudit
import RHQuarterTrace
import RHReturn
import RHFrameReturn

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


/-- Compare uses of the adjoint on the same recovered datum.
    A path trace is tested at a single shared shift. There is no
    identification of this trace with an analytic zeta function. -/
def PositiveReturn (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  FrameLaws Q e o f K L ∧ BandLaws Q e o ∧ QuarterLaws Q e o i ∧ QuarterTraceLaws Q e o i ∧
  IntervalLaws Q e o f i K L ∧
  ProductAdjointLaws Q e o ∧ SelfComparison Q e o f i ∧
  (∀ z b, Aligned Q e z → PathTrace Q e o (Gaussian Q e o i) K L z b o →
    am_star Q e o z z ∧ ∃ a, ro_positive Q e o a ∧ IntrinsicSum Q z a o) ∧
  (∀ s c z b, Casimir Q e o s c → IntrinsicSum Q c e z →
    PathTrace Q e o (Gaussian Q e o i) K L z b o → (¬ am_star Q e o s s) ∧ Critical Q e o s)

theorem positive_return (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : PositiveReturn Q e o f i K L := by
  have laws := interval_laws w pin k' l' hi
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  exact ⟨frame_laws w pin k' l',band_laws w pin,quarter_laws w pin hi,quarter_trace_laws w pin hi,laws,product_adjoint_laws w pin,
    self_comparison w pin laws.1.2.2.2.2,
    fun _ _ rz path => ⟨(trace_energy w pin hi eq k' l' rz path).1,
      trace_negative w pin hi eq k' l' rz path⟩,
    fun _ _ _ _ => trace_line w pin hi eq k' l'⟩

theorem positive_return_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ PositiveReturn Q e o f i K L ∧
      hs_member K L (PositiveReturn Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := positive_return w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem positive_return_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ PositiveReturn Q e o f i K L ∧
      hs_member K L (PositiveReturn Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,positive_return_from_datum h⟩

#print axioms PositiveReturn
#print axioms positive_return
#print axioms positive_return_from_datum
#print axioms positive_return_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
