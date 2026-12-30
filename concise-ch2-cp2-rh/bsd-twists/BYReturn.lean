import BYFamily
import BYExample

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The same graph reads the original curve and the entire family.
    All count abscissas occur on some member. The unit member has
    an explicit exchange even though the starting family is finite. -/
def BYResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BXResult Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q E j k W, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n E ∧ BSDCubic Q e o K L i p n E ∧
      am_mul Q e o n n j ∧ am_mul Q e o q j k ∧ IntrinsicSum Q W n o ∧
      BHOne Q e o n j E W ∧
      (∀ d, rc_count Q e o d → ¬ SameRow Q d o →
        (∃ c u, hs_cube Q e o d c ∧ am_mul Q e o u n d) ∧
        ∀ c u, hs_cube Q e o d c → am_mul Q e o u n d → BYFamily Q e o K L i p n q k d c u) ∧
      (∀ x, rc_count Q e o x → ∃ b u d c r m U, hs_cube Q e o x b ∧ IntrinsicSum Q b E u ∧
        rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o u n d ∧ hs_cube Q e o d c ∧
        BYChord Q e o n c u x U r m) ∧
      (∃ u, BYFamily Q e o K L i p n q k e e u ∧ BYExample Q e o i p n q j u) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      ∀ C, HVSequence Q e o i p C →
        ∃ z, IntrinsicSum Q q z o ∧ BSDOrderOne Q o C z ∧
          BQExchange Q e o n j E W k C z e e ∧
          ∀ d c, rc_count Q e o d → ¬ SameRow Q d o → hs_cube Q e o d c →
            BQCount Q e o n c q ∧ BXSecond Q e o c n j z

theorem by_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BYResult Q e o K L := by
  have old := bx_result w kc lc
  refine ⟨old,?_⟩
  intro i hi
  obtain ⟨n,p,q,E,j,k,W,two,prime,ei,hp,pn,en,eight,curve,nn,qj,Wn,gen,_,_,_,_,existsC,laws⟩ :=
    old.2 i hi
  have family := fun d (hd : rc_count Q e o d) nd c u cube un =>
    by_family (c:=c) (u:=u) w kc lc hi hp pn two en prime nn qj hd nd cube un
  have rn := cd_axis w prime.1
  refine ⟨n,p,q,E,j,k,W,two,prime,ei,hp,pn,en,eight,curve,nn,qj,Wn,gen,?_,
    fun _ => by_cover w kc lc hi hp pn two en eight,?_,existsC,?_⟩
  · intro d hd nd
    obtain ⟨c,cube,_⟩ := denominator_cube w (cd_axis w hd)
    obtain ⟨u,nu⟩ := by_div w rn prime.2.1 d
    have ru := bp_div w (zr_whole w (.inl prime.1)) (zr_whole w (.inl hd)) prime.2.1 nu
    exact ⟨⟨c,u,cube,aq_comm w nu (zr_axis w ru)⟩,family d hd nd⟩
  · obtain ⟨u,_,_,_,_,un,_⟩ := am_inverse w rn prime.2.1
    have small := family e (count_one w) (am_one_live w) e u ⟨e,am_one_left,am_one_left⟩ un
    exact ⟨u,small,by_example w kc lc hi hp pn two en nn small.2.1 small.2.2.1 un⟩
  intro C seq
  obtain ⟨_,⟨_,_,z,roots,_,_,order,_⟩,law⟩ := laws C seq
  have rz := (bd_axis w roots.1).2.2.2
  have qz := (bm_zero w hi hp pn seq en rz).mp order
  have exchange := ((law z rz).2 e e am_unit (am_one_live w) am_unit (am_one_live w)).mpr order
  refine ⟨z,qz,order,exchange,?_⟩
  intro d c hd _ cube
  have counts := by_counts w hi prime two en nn hd cube
  have bad := (counts.2.2 n prime).1.mpr (.inl am_refl)
  exact ⟨counts.1,bx_second w two prime en nn qz bad counts.2.1.1⟩

/-- The locked input. Record the result only after constructing it. -/
theorem by_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BYResult Q e o K L ∧ hs_member K L (BYResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := by_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BYResult
#print axioms by_result
#print axioms by_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
