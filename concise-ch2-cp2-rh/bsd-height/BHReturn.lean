import BHOne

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


/-- One generator in addition to the point with blank ordinate.
    Every realized prime order recognizes exactly the points
    generated without that additional blank ordinate. -/
def BHResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BDResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q c j k W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
      am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
      BHOne Q e o n j c W ∧
      (∀ S, BGClosed Q e o n c S → S W → S n → ∀ x U, BJPoint Q e o c x U → S x) ∧
      (∀ x U, BJPoint Q e o c x U → (BHReach Q e o n j c x U ↔ BJTrace Q e o K L i p x)) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        BDLaw Q e o K L i p c j C ∧
        ∃ x y s, BDRoots Q e o K L C j x y s ∧ IntrinsicSum Q q s o ∧ BSDOrderOne Q o C s ∧
          ∀ r, Aligned Q e r → ¬ SameRow Q r o →
            ∀ x U, BJPoint Q e o c x U → (BHReach Q e o n j c x U ↔ BJGap Q e o C s r x)

theorem bh_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BHResult Q e o K L := by
  have old := bd_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,Wpt,ept,npt,tr,sq,badN,
    _,_,_,even,_,_,trace,⟨C₀,seq₀⟩,graphs⟩ := old.1.1.1.2 i hi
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
  have reach := fun x U => bh_reach (x:=x) (U:=U) w kc lc hi hp pn two en curve nn qj Wn
    last badN step ⟨j,tr,sq⟩ trace
  have inf := bp_infinite w kc lc hi hp pn two en curve prime nn qj cube ept
  have gen := bh_one w kc lc hi hp pn two en curve nn qj Wn anchor first last inf all trace even reach
  refine ⟨n,p,q,c,j,k,W,two,prime,ei,hp,pn,en,cube,curve,nn,qj,Wn,gen,?_,reach,⟨C₀,seq₀⟩,?_⟩
  · intro S closed base start x U pt
    exact gen.2.2.2.1 (fun x _ => S x) closed base start x U pt
  intro C seq
  have law := bm_law (W:=W) (k:=k) w kc lc hi hp pn two en curve ei seq one
  obtain ⟨x,y,s,roots⟩ := bd_roots w kc lc hi hp pn seq two en nn
  have order := (bd_order w hi hp pn seq two en nn roots.1).mpr am_refl
  have qs := (bm_zero w hi hp pn seq en (bd_axis w roots.1).2.2.2).mp order
  refine ⟨bd_law w kc lc hi hp pn seq two en nn ei curve law,x,y,s,roots,qs,order,?_⟩
  intro r rr nr u U pt
  have eq := fun t => bj_change (t:=t) w kc lc hi hp pn seq en qs rr nr (zr_axis w pt.1)
  refine (reach u U pt).trans ⟨?_,?_⟩
  · exact fun ⟨t,read,square⟩ => ⟨t,(eq t).mpr read,square⟩
  exact fun ⟨t,change,square⟩ => ⟨t,(eq t).mp change,square⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bh_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BHResult Q e o K L ∧ hs_member K L (BHResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bh_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BHResult
#print axioms bh_result
#print axioms bh_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
