import BFPair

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


/-- Complete the comparison at every turn. Both actual signs on
    each fixed graph give the four-class law on the same member. -/
def BFResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BSResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j k W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
      FibrePoint Q e o c W o ∧ FibrePoint Q e o c e q ∧ FibrePoint Q e o c n j ∧
      BPTrace Q e o K L i p n j ∧ BPSquare Q e o j ∧ ¬ BPFromContact Q e o c n ∧
      (∀ a s, am_mul Q e o a a s → IntrinsicSum Q q s o →
        BFExact Q e o K L i p n q c W j k a) ∧
      BFOrbit Q e o K L i p n c W ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        ∃ (T : X → X → X → (X → X → X → Prop) → Prop) (α : Type)
          (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
          (A B : X → X → (α → X) → (α → X) → Prop), ∃ J H N,
          HVCopy Q e o K L i p C T I F ι A B ∧ HQTwin Q e o I F ι A J H N ∧
          BIBalance Q e o i K L C H (HKJoin ι ι A A o o) N ∧
          BSVisible Q e o K L i p n q c W C H (HKJoin ι ι A A o o) N ∧
          ∃ x y a b s h g, Aligned Q e h ∧ am_mul Q e o i h a ∧ am_mul Q e o a a s ∧
            Aligned Q e g ∧ am_mul Q e o i g b ∧ am_mul Q e o b b s ∧ IntrinsicSum Q a b o ∧
            ¬ SameRow Q h g ∧ IntrinsicSum Q q s o ∧
            BISplit Q e o i n K L C H (HKJoin ι ι A A o o) N x y a s h ∧
            BSDOrderOne Q o C s ∧ BIOrderTwo Q e o C s ∧
            BFExact Q e o K L i p n q c W j k a ∧ BFExact Q e o K L i p n q c W j k b

theorem bf_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BFResult Q e o K L := by
  have old := bs_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,W,two,prime,ei,hp,pn,en,cube,curve,nn,Wn,Wpt,ept,npt,tr,sq,badN,
    read,existsC,graphs⟩ := old.2 i hi
  obtain ⟨k,qj,_⟩ := am_total w (cd_axis w (count_prime_three w two (an_swap w en)).1) j
  obtain ⟨l,qn,_⟩ := am_total w (ad_axis w qj) n
  obtain ⟨badW,badE⟩ := bp_exclude w kc lc hi hp pn two en curve nn qj Wn Wpt
  have exactAt := fun a s (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o) =>
    bf_exact w kc lc hi hp pn two prime en curve nn qn qj Wn Wpt ept npt badW aa qs
      (read a s aa qs) badE badN
  refine ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,Wpt,ept,npt,
    tr,sq,badN,exactAt,?_,existsC,?_⟩
  · obtain ⟨C,seq⟩ := existsC
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,vis⟩ := graphs C seq
    obtain ⟨_,_,_,_,a,_,s,_,_,_,_,_,_,val,_,_,aa,_,_,_,_,_,split,_⟩ := vis.2
    have qs := ((bsd_coefficient w hi hp pn en (am_closed w aa val.1)).mp (hv_at seq split.1)).1
    exact bf_orbit w Wn (exactAt a s aa qs)
  intro C seq
  obtain ⟨T,α,I,F,ι,A,B,J,H,N,copy,twin,balance,vis⟩ := graphs C seq
  obtain ⟨x,y,h,g,a,b,s,_,_,_,_,_,_,val,rh,ih,aa,rg,ig,bb,opp,diff,split,_⟩ := vis.2
  have qs := ((bsd_coefficient w hi hp pn en (am_closed w aa val.1)).mp (hv_at seq split.1)).1
  have ranks := balance.1 h a s rh ih aa
  have one := ranks.1.mpr split.2.2.2.1
  have both := ranks.2.1.mpr split.2.2.2.2.1
  exact ⟨T,α,I,F,ι,A,B,J,H,N,copy,twin,balance,vis,x,y,a,b,s,h,g,rh,ih,aa,rg,ig,bb,opp,diff,qs,
    split,one,both,exactAt a s aa qs,exactAt b s bb qs⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bf_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BFResult Q e o K L ∧ hs_member K L (BFResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bf_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BFResult
#print axioms bf_result
#print axioms bf_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
