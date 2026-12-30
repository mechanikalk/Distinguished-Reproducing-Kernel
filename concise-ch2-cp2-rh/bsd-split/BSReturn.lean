import BSVisible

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


/-- The point, chord, trace and Gram comparisons all use one selected
    prime. There are actual rational points in four distinct classes. -/
def BSResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BPResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ IntrinsicSum Q W n o ∧
      FibrePoint Q e o c W o ∧ FibrePoint Q e o c e q ∧ FibrePoint Q e o c n j ∧
      BPTrace Q e o K L i p n j ∧ BPSquare Q e o j ∧ ¬ BPFromContact Q e o c n ∧
      (∀ a s, am_mul Q e o a a s → IntrinsicSum Q q s o →
        BSReading Q e o K L i p n q c W a) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        ∃ (T : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
          (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
          (A B : X → X → (α → X) → (α → X) → Prop), ∃ J H N,
          HVCopy Q e o K L i p C T I F ι A B ∧ HQTwin Q e o I F ι A J H N ∧
          BIBalance Q e o i K L C H (HKJoin ι ι A A o o) N ∧
          BSVisible Q e o K L i p n q c W C H (HKJoin ι ι A A o o) N

theorem bs_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSResult Q e o K L := by
  have old := bp_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,_,nn,qj,Wn,Wpt,ept,npt,
    _,_,inf,badW,badE,_⟩ := old.2 i hi
  obtain ⟨trace,sq,badN⟩ := bs_obstruction w kc lc hi hp pn two en curve nn qj npt
  have read := fun a s (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o) =>
    bs_reading w kc lc hi hp pn two en curve nn qj Wn Wpt ept npt inf badW badE badN aa qs
  refine ⟨n,p,q,c,j,W,two,prime,ei,hp,pn,en,cube,curve,nn,Wn,Wpt,ept,npt,
    trace,sq,badN,read,?_,?_⟩
  · exact ⟨HVNext Q e o (HVId e o) n,fun _ start step => step e (HVId e o) p p n start hp
      (am_one_right w (gaussian_axis w hp.1)) pn⟩
  intro C seq
  have junction := fun x y a z (val : ap_value Q e o x y a) (aa : am_mul Q e o a a z) =>
    bsd_junction w kc lc hi two ei hp pn en val aa
  have graph := bsd_graph w kc lc hi hp (old.1.2.2.2.2 i hi).1 seq
    (fun _ _ _ _ val aa => (junction _ _ _ _ val aa).2.2.1 C seq)
  obtain ⟨T,α,I,F,ι,A,B,J,H,N,copy,twin,bal,_⟩ := graph
  have both := bi_balance w hi kc lc seq twin bal
  obtain ⟨_,_,_,_,_,_,_,hit,_⟩ := old.1.2.2.1
  exact ⟨T,α,I,F,ι,A,B,J,H,N,copy,twin,both,bs_visible w hi hp pn en seq
    twin.1 twin.2.2.2.1 (bi_law w hi kc lc seq) both junction read hit⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bs_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSResult Q e o K L ∧ hs_member K L (BSResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bs_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSResult
#print axioms bs_result
#print axioms bs_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
