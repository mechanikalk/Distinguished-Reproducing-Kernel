import BSDReturn
import BPLaws
import BPFinite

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


/-- Keep the prime, curve and traces found from the split cell. Read
    rational point relations on that same member at every turn. -/
def BPResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSDResult Q e o K L ∧
  ∀ i, Turn Q e o i → ∃ n p q c j k W,
    IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
    hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧ BSDChord Q e o K L i p n q c ∧
    am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
    FibrePoint Q e o c W o ∧ FibrePoint Q e o c e q ∧ FibrePoint Q e o c n j ∧
    (∃ A, BPTrace Q e o K L i p W A ∧ SameRow Q k A) ∧
    BPLaws Q e o K L i p n c k ∧ BPInfinite Q e o K L i p n q c ∧
    ¬ BPFromContact Q e o c W ∧ ¬ BPFromContact Q e o c e ∧
    ∃ z r y, ZRational Q e o z ∧ ZRational Q e o y ∧ FibrePoint Q e o c z y ∧
      BPFromContact Q e o c z ∧ IntrinsicSum Q z n r ∧ am_mul Q e o j r e ∧
      ¬ SameRow Q z e ∧ ¬ SameRow Q z n ∧ ¬ FibrePoint Q e o c z r ∧
      ∀ t, BPTrace Q e o K L i p z t → BPSquare Q e o t ∧ ¬ FibrePoint Q e o c z t

theorem bp_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BPResult Q e o K L := by
  have base := bsd_result w kc lc
  refine ⟨base,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,two,prime,ei,hp,pn,en,cube,_,curve,chord,_⟩ := (base.2.2.2.2 i hi).2.2
  obtain ⟨W,j,Wn,nn',rW,_,rq,_,y0,_,ept,_,npt,_⟩ := id chord
  have nn := (ri_double w two).mpr nn'
  obtain ⟨k,qj,_⟩ := am_total w (zr_axis w ((field_rational w).mp rq)) j
  obtain ⟨A,read,_⟩ := bp_read w kc lc hi hp pn two en ((field_rational w).mp rW)
  have excluded := bp_exclude w kc lc hi hp pn two en curve nn qj Wn y0
  exact ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,chord,nn,qj,Wn,y0,ept,npt,
    ⟨A,read,bp_anchor_value w kc lc hi hp pn two en nn qj Wn read⟩,
    bp_laws w kc lc hi hp pn two en curve nn qj Wn,
    bp_infinite w kc lc hi hp pn two en curve prime nn qj cube ept,excluded.1,excluded.2,
    bp_escape w kc lc hi hp pn two en curve nn qj ept excluded.2⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bp_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BPResult Q e o K L ∧ hs_member K L (BPResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bp_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BPResult
#print axioms bp_result
#print axioms bp_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
