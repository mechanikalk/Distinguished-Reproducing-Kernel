import BRFixed
import BRSeven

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}


/-- Compare fixed and moving abscissas on the same prime graph.
    Repeated contact itself works with every whole constant term. -/
def BRResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BRFixed Q e o K L ∧ ∀ i, Turn Q e o i →
    ∃ n p q j k l, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
      IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
      IntrinsicSum Q e n q ∧ am_mul Q e o n n j ∧
      am_mul Q e o q j k ∧ IntrinsicSum Q q q l ∧
      (∀ c x y, Whole Q e o c → BJPoint Q e o c x y → ¬ SameRow Q y o →
        BROdd Q e o n x → BRRun Q e o x y c) ∧
      (∀ d c u, rc_count Q e o d → ¬ SameRow Q d o → hs_cube Q e o d c →
        am_mul Q e o u n d → ∀ A B, ZRational Q e o A → IntrinsicSum Q A d B →
          ¬ SameRow Q B o → BRMove Q e o i p n k c u A B) ∧
      BRSeven Q e o i p n q j k l

theorem br_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BRResult Q e o K L := by
  have fixed := br_fixed w kc lc
  refine ⟨fixed,?_⟩
  intro i hi
  obtain ⟨n,p,q,_,j,k,l,_,_,_,two,prime,ei,hp,pn,en,_,nn,qj,qq,_,_,_,
    all,_,_,_,_,_,_,existsC,laws⟩ := fixed.2 i hi
  have move : ∀ d c u, rc_count Q e o d → ¬ SameRow Q d o → hs_cube Q e o d c →
      am_mul Q e o u n d → ∀ A B, ZRational Q e o A → IntrinsicSum Q A d B →
      ¬ SameRow Q B o → BRMove Q e o i p n k c u A B := by
    intro d c u hd nd cube un A B
    have nu := fun uo => nd ((am_zero w un).mpr (.inl uo))
    have hu := bp_div w (zr_whole w (.inl prime.1)) (zr_whole w (.inl hd))
      prime.2.1 (aq_comm w un (cd_axis w prime.1))
    exact br_move w kc lc hi hp pn two en nn qj qq prime hd cube hu nu un
  refine ⟨n,p,q,j,k,l,two,prime,ei,hp,pn,en,nn,qj,qq,
    fun _ _ _ => br_run w two prime en nn,move,?_⟩
  obtain ⟨d,le⟩ := (an_group w).reversible.toProbeSum.total l e
  have hq := count_add w (count_one w) prime.1 en
  have hd := rc_succ (count_add w hq hq qq) le
  have nd : ¬ SameRow Q d o := by
    intro eq
    have ev : BPEven Q e o n d := ⟨o,.inl (rc_null am_refl),
      am_move w (am_zero_right w (cd_axis w prime.1)) am_refl am_refl (am_rev eq)⟩
    exact bp_odd_one w prime (bp_even_diff w ev ⟨q,.inl hq,(ri_double w two).mpr qq⟩ (an_swap w le))
  obtain ⟨⟨c,V,u,F,A,J,cube,Vd,un,dd,qd,AJ⟩,get⟩ := all d (zr_whole w (.inl hd)) nd
  obtain ⟨member,base⟩ := get c V u F A J cube Vd un dd qd AJ
  refine br_seven w two prime en nn qq le hd nd cube un qd AJ member (base hd).2
    (move d c u hd nd cube un) existsC ?_
  intro C seq
  obtain ⟨_,s,qs,order,_⟩ := laws C seq
  exact ⟨s,qs,order⟩

/-- The locked input. Record the result only after constructing it. -/
theorem br_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BRResult Q e o K L ∧ hs_member K L (BRResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := br_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BRResult
#print axioms br_result
#print axioms br_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
