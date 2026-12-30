import BJReturn
import BGVisit
import BGStep
import BGOne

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


/-- A simple trace zero and one independent answer on the points
    selected by the same graph. Also retain the individual tangent
    sources, the line closure and the reduction for generation. -/
def BGResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BJResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j k W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
      FibrePoint Q e o c W o ∧ FibrePoint Q e o c e q ∧ FibrePoint Q e o c n j ∧
      BPTrace Q e o K L i p n j ∧ BPSquare Q e o j ∧ ¬ BPFromContact Q e o c n ∧
      BJPoint Q e o c W o ∧ BJPoint Q e o c e q ∧ BJPoint Q e o c n j ∧
      (∀ z, BPFromContact Q e o c z ↔ BGExact Q e o K L i p n c W k z) ∧
      BGOne Q e o n j c (BJTrace Q e o K L i p) ∧
      BGClosed Q e o n c (fun x => SameRow Q x W) ∧
      (∀ x U, BJPoint Q e o c x U → BJTrace Q e o K L i p x → ¬ SameRow Q n x →
        BGStep Q e o K L i p n j c W k x U) ∧
      (∀ S, BGClosed Q e o n c S → S W → (S n ↔ S e) ∧
        (S n → ((∀ x U, BJPoint Q e o c x U → S x) ↔
          (∀ x U, BJPoint Q e o c x U → BJTrace Q e o K L i p x → S x)))) ∧
      (∀ (I : X → Prop) (H : (X → X → Prop) → X → Prop), IndexSum Q o I H →
        (∀ u, I u → ZRational Q e o u) →
        ∃ z Z T, BJPoint Q e o c z Z ∧ BGExact Q e o K L i p n c W k z ∧
          BGStep Q e o K L i p n j c W k z Z ∧ BPTrace Q e o K L i p z T ∧
          (∀ u, I u → ¬ SameRow Q z u ∧ ¬ SameRow Q T u) ∧
          ∀ S, BGClosed Q e o n c S → S W → S n → S z) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C → ∃ s, IntrinsicSum Q q s o ∧ BSDOrderOne Q o C s ∧
        ∀ r, Aligned Q e r → ¬ SameRow Q r o → BGOne Q e o n j c (BJGap Q e o C s r)

theorem bg_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BGResult Q e o K L := by
  have old := bj_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,Wpt,ept,npt,tr,sq,badN,
    _,_,_,even,_,_,trace,⟨C₀,seq₀⟩,graphs⟩ := old.2 i hi
  have rn := zr_whole w (.inl prime.1)
  have re := zr_whole w (.inl (count_one w))
  have anchor : BJPoint Q e o c W o :=
    ⟨zr_neg w rn (an_swap w Wn),zr_whole w (.inl (rc_null am_refl)),Wpt⟩
  have first : BJPoint Q e o c e q := ⟨re,zr_add w re rn en,ept⟩
  have last : BJPoint Q e o c n j := ⟨rn,zr_mul w rn rn nn,npt⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all,_⟩ :=
    graphs C₀ seq₀
  have sources := fun z => bg_exact (z:=z) w kc lc hi hp pn two en curve nn qj Wn anchor all trace
  have one := bg_one w kc lc hi hp pn two en curve nn last ⟨j,tr,sq⟩ badN all trace even sources
    (A₀:=BJTrace Q e o K L i p) (fun _ _ _ => Iff.rfl)
  have step := fun x U => bg_step (x:=x) (U:=U) w kc lc hi hp pn two en curve nn qj Wn
    anchor first last all ⟨j,tr,sq⟩ badN trace even
  have ref := bg_original w two en nn Wn
  refine ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,Wpt,ept,npt,tr,sq,badN,
    anchor,first,last,sources,one,bg_single w curve Wn,step,?_,?_,⟨C₀,seq₀⟩,?_⟩
  · intro S closed base
    exact ⟨⟨closed W o n j e q anchor last first ref.1 base,
      closed W o e q n j anchor first last ref.2 base⟩,
      fun start => ⟨fun h x U pt _ => h x U pt,
        bg_cover w kc lc hi hp pn two en curve nn qj Wn anchor first last all trace closed base start⟩⟩
  · intro I H idx rat
    obtain ⟨z,Z,T,visit,rz,rZ,onZ,hit,read,_,_,square,out⟩ :=
      (bp_infinite w kc lc hi hp pn two en curve prime nn qj cube ept).2 I H idx rat
    have pt : BJPoint Q e o c z Z := ⟨rz,rZ,onZ⟩
    have ne := fun eq => badN (bs_move_contact w hit (am_rev eq))
    refine ⟨z,Z,T,pt,(sources z).mp hit,step z Z pt ⟨T,read,square⟩ ne,read,out,?_⟩
    intro S closed base start
    exact (bg_visit w two curve first visit closed
      (closed W o n j e q anchor last first ref.1 base start)).2
  intro C seq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,_,_,_,_,_,_,_,_,_,_,qs,_,order,_,_,_,vis⟩ :=
    graphs C seq
  refine ⟨s,qs,order,?_⟩
  intro r rr nr
  exact bg_one w kc lc hi hp pn two en curve nn last ⟨j,tr,sq⟩ badN all trace even sources
    (fun _ _ pt => bg_gap w (vis r rr nr).1 pt)

/-- The locked input. Record the result only after constructing it. -/
theorem bg_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BGResult Q e o K L ∧ hs_member K L (BGResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bg_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BGResult
#print axioms bg_result
#print axioms bg_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
