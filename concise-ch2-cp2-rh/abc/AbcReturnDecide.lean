import AbcFanLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Replace the two factors of the square in turn. Adding the unit
    preserves agreement of the returns at the same modulus. -/
theorem abc_return_move (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : CongruentCount Q e o c x y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b)
    (ai : IntrinsicSum Q a e i) (bj : IntrinsicSum Q b e j)
    (ci : CountDvd Q e o c i) : CountDvd Q e o c j := by
  obtain ⟨t,_,yx⟩ := cd_mul w hy hx
  have at' := residue_mul_right w hc nc xy hx xx yx
  have tb := residue_mul_right w hc nc xy hy (aq_comm w yx (cd_axis w hx)) yy
  have ab := residue_trans w hc at' tb
  exact residue_dvd_transport w hc (residue_add_right w hc nc ab (count_one w) ai bj) ci

/-- Every successful input has a successful remainder below c.
    A negative scan there excludes all inputs, including later ones. -/
theorem abc_return_decide (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) :
    TurnRoot Q e o c ∨ ¬ TurnRoot Q e o c := by
  let T := fun x => ∃ a i, am_mul Q e o x x a ∧ IntrinsicSum Q a e i ∧ CountDvd Q e o c i
  have test : ∀ x, rc_count Q e o x → T x ∨ ¬ T x := by
    intro x hx
    obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
    obtain ⟨i,ai⟩ := (an_group w).reversible.toProbeSum.total a e
    rcases cd_decide w hc (rc_succ ha ai) with ci|no
    · exact .inl ⟨a,i,xx,ai,ci⟩
    right
    rintro ⟨b,j,xb,bj,cj⟩
    exact no (abc_return_move w hc nc hx hx (residue_refl w hx hc nc) xb xx bj ai cj)
  have move : ∀ x y, rc_count Q e o x → rc_count Q e o y → SameRow Q x y → T x → T y := by
    rintro x y _ _ xy ⟨a,i,xx,ai,ci⟩
    exact ⟨a,i,am_move w xx xy xy am_refl,ai,ci⟩
  rcases abc_quiet_scan w T test move hc with ⟨x,hx,_,a,i,xx,ai,ci⟩|none
  · exact .inl ⟨x,a,i,hx,xx,ai,ci⟩
  right
  rintro ⟨x,a,i,hx,xx,ai,ci⟩
  obtain ⟨q,r,hq,hr,small,p,cq,pr⟩ := residue_exists w hx hc nc
  have rx := residue_add_multiple w hr hc nc hq cq (an_swap w pr)
  obtain ⟨b,_,rr⟩ := cd_mul w hr hr
  obtain ⟨j,bj⟩ := (an_group w).reversible.toProbeSum.total b e
  exact none r hr small ⟨b,j,rr,bj,abc_return_move w hc nc hx hr (residue_symm rx) xx rr ai bj ci⟩

#print axioms abc_return_move
#print axioms abc_return_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
