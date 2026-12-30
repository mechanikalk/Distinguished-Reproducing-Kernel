import BSDDescent
import BSDJunction
import BSDPositive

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


/-- Existential quantification over orders is explicit. There is no
    identification of walks having only their endpoint in common. -/
theorem bsd_detect_order (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (aa : am_mul Q e o a a z) :
    ProbeTrace Q e o K L i a v o ↔
      ∃ C, HVSequence Q e o i v C ∧ BSDOrderOne Q o C z := by
  refine (hv_trace w hi kc lc aa).trans ⟨?_,?_⟩
  · rintro ⟨t,coeff⟩
    obtain ⟨C,seq,val⟩ := hv_order coeff
    exact ⟨C,seq,t,val,(hv_live w hi kc lc (am_closed w aa (ad_axis w aa)) coeff).2⟩
  rintro ⟨C,seq,t,val,_⟩
  exact ⟨t,hv_at seq val⟩

/-- On rational reports, a zero in any finite word detects the same
    failure of rational recovery. The selected prime already sees it.
    Repetition at that prime detects it precisely at odd powers. -/
def BSDDetection (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p x y a z : X) : Prop :=
  ∀ k l, K x y k → L x y l → UnitField Q e o k → UnitField Q e o l →
    ((∃ v C, HVSequence Q e o i v C ∧ BSDOrderOne Q o C z) ↔ ¬ UnitField Q e o a) ∧
    (∀ u, PrimeEquation Q e o i u →
      ((∃ C, HVSequence Q e o i u C ∧ BSDOrderOne Q o C z) ↔
        ¬ UnitField Q e o a ∧ Associate Q e o i p u)) ∧
    ∀ b v, rpow_at Q e o p b v →
      ((∃ C, HVSequence Q e o i v C ∧ BSDOrderOne Q o C z) ↔
        ¬ UnitField Q e o a ∧
          ∃ r s, rc_count Q e o r ∧ IntrinsicSum Q r r s ∧ IntrinsicSum Q s e b)

theorem bsd_detection (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (xy : ap_value Q e o x y a) (aa : am_mul Q e o a a z)
    (junction : BSDJunction Q e o K L i p n q x y a z) :
    BSDDetection Q e o K L i p x y a z := by
  intro k l xk xl rk rl
  have hidden := fun na => (bsd_descent w kc lc xy xk xl).2.mpr ⟨rk,rl,na⟩
  have read := fun v => bsd_detect_order (v:=v) w kc lc hi aa
  have loss : ∀ v, ProbeTrace Q e o K L i a v o → ¬ UnitField Q e o a :=
    fun _ trace ra => (bsd_rational w kc lc hi ((field_rational w).mp ra) trace).2 am_refl
  have repeat' := junction.2.2.2.2.2.1
  refine ⟨⟨?_,fun na => ⟨p,(read p).mp (junction.1.mp (hidden na))⟩⟩,?_,?_⟩
  · rintro ⟨v,hit⟩
    exact loss v ((read v).mpr hit)
  · intro u hu
    refine (read u).symm.trans ⟨?_,?_⟩
    · intro trace
      have na := loss u trace
      exact ⟨na,((repeat' (hidden na)).1 u hu).mp trace⟩
    exact fun pair => ((repeat' (hidden pair.1)).1 u hu).mpr pair.2
  intro b v pow
  refine (read v).symm.trans ⟨?_,?_⟩
  · intro trace
    have na := loss v trace
    exact ⟨na,((repeat' (hidden na)).2 b v pow).mp trace⟩
  exact fun pair => ((repeat' (hidden pair.1)).2 b v pow).mpr pair.2

#print axioms bsd_detect_order
#print axioms BSDDetection
#print axioms bsd_detection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
