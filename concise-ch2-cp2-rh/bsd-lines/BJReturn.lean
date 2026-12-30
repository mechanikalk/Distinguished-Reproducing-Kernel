import BJVisible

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


/-- Read the common curve and the same graph by finite chords
    and shifts of the two measured columns. -/
def BJResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BFResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j k W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
      FibrePoint Q e o c W o ∧ FibrePoint Q e o c e q ∧ FibrePoint Q e o c n j ∧
      BPTrace Q e o K L i p n j ∧ BPSquare Q e o j ∧ ¬ BPFromContact Q e o c n ∧
      BJReach Q e o n c ∧ BJChoice Q e o n q c j ∧ BJControl Q e o n q c W j ∧
      BJRule Q e o n c (BFEven Q e o n c W) ∧
      BFEven Q e o n c W W o ∧ ¬ BFEven Q e o n c W e q ∧
      BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        BJMirror Q e o n j C ∧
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
            BFExact Q e o K L i p n q c W j k a ∧ BFExact Q e o K L i p n q c W j k b ∧
            ∀ r, Aligned Q e r → ¬ SameRow Q r o →
              BJVisible Q e o K L i p n c W a C s r ∧ BJVisible Q e o K L i p n c W b C s r

theorem bj_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BJResult Q e o K L := by
  have old := bf_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,Wpt,ept,npt,tr,sq,badN,
    _,_,existsC,graphs⟩ := old.2 i hi
  have rn := zr_whole w (.inl prime.1)
  have re := zr_whole w (.inl (count_one w))
  have anchor : BJPoint Q e o c W o :=
    ⟨zr_neg w rn (an_swap w Wn),zr_whole w (.inl (rc_null am_refl)),Wpt⟩
  have first : BJPoint Q e o c e q := ⟨re,zr_add w re rn en,ept⟩
  have last : BJPoint Q e o c n j := ⟨rn,zr_mul w rn rn nn,npt⟩
  have ref := bj_reference w two en nn Wn
  have reach := bj_reach w kc lc hi hp pn two en curve nn qj Wn anchor first last ref
  obtain ⟨C₀,seq₀⟩ := existsC
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all,_⟩ :=
    graphs C₀ seq₀
  obtain ⟨trace,even⟩ := bj_laws w rn all
  obtain ⟨_,_,_,_,_,_,_,_,yes,_,_,no,_⟩ := all.2.2.1
  have control := bj_control w all anchor first last ref reach
  refine ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,Wpt,ept,npt,tr,sq,badN,
    reach,bj_choice all first last trace even,control,even,yes,no,trace,⟨C₀,seq₀⟩,?_⟩
  intro C seq
  obtain ⟨T,α,I,F,ι,A,B,J,H,N,copy,twin,balance,vis,x,y,a,b,s,h,g,rh,ih,aa,rg,ig,bb,opp,diff,
    qs,split,one,both,left,right⟩ := graphs C seq
  refine ⟨bj_mirror w hi seq pn two nn,T,α,I,F,ι,A,B,J,H,N,copy,twin,balance,vis,
    x,y,a,b,s,h,g,rh,ih,aa,rg,ig,bb,opp,diff,qs,split,one,both,left,right,?_⟩
  intro r rr nr
  have change := fun x t (rx : Aligned Q e x) =>
    bj_change (t := t) w kc lc hi hp pn seq en qs rr nr rx
  exact ⟨bj_visible w rn anchor left trace even control change,
    bj_visible w rn anchor right trace even control change⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bj_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BJResult Q e o K L ∧ hs_member K L (BJResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bj_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BJResult
#print axioms bj_result
#print axioms bj_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
