import TempShell
import TempTailOrder


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release

open NativeIncidencePlane (Power)
variable {i j : Nat} {h k l : X}

/-- Shell response goes below every reciprocal mark on all sufficiently
    late diagonal frontiers. The comparison (mJ)^b < d^a uses only the
    recovered order and natural powers, even when a b-th root is absent. -/
def Decays (K : X → X → X → Prop) (e f : X) (a b : Nat) :=
  ∀ m, Mark (Links K) e m → ∃ n : Nat, ∀ i, n ≤ i → ∀ x, Front K i x →
    ∀ d g z v u, Shell K e f x d g → Times (Links K) e f m g z →
      Power (Links K) e f z b v → Power (Links K) e f d a u → NormLess (Links K) e v u

theorem marked_power (p : Spine Q e f o) (mk : Mark Q e m) (pow : Power Q e f m j t) :
    Mark Q e t := by
  induction j generalizing t with
  | zero =>
    obtain ⟨_,rfl⟩ := pow
    exact depth_unit p
  | succ _ ih =>
    obtain ⟨_,prev,mul⟩ := pow
    exact mark_mul p (ih prev) mk mul

theorem below (law : ReturnsAt K e f o) (lt : j < i) : Decays K e f i j := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  intro m mk
  obtain ⟨t,pm,_⟩ := powers p mk.radial j
  obtain ⟨n,large⟩ := far law (marked_power p mk pm)
  refine ⟨n,?_⟩
  intro l nl x fx d g z v u sg mg pz pd
  obtain ⟨a,out⟩ := predecessor fx
  obtain ⟨sj,jd,_⟩ := shell_bounds law out sg
  obtain ⟨sd,ed,_⟩ := diagonal law sg.1
  have td := large (l+1) (Nat.le.step nl) d ⟨x,fx,sg.1⟩
  exact tail_cool p anc ab sd sj ed lt jd mk pm td mg pz pd

/-- At or above the critical temperature the mark two is an obstruction
    on every front. This also constructs all terms in the failed test. -/
theorem obstructed (law : ReturnsAt K e f o) (le : i ≤ j)
    (two : Plus (Links K) e f e e m) (k : Nat) :
    ∃ x d g z v u, Front K k x ∧ Shell K e f x d g ∧ Times (Links K) e f m g z ∧
      Power (Links K) e f z j v ∧ Power (Links K) e f d i u ∧ NormBelow (Links K) e f u v := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨x,_,fx⟩ := front law (A:=fun _ _ => True) ⟨o,True.intro⟩
    (fun _ _ _ _ _ => True.intro) k
  obtain ⟨_,out⟩ := predecessor fx
  obtain ⟨d,_,row,_⟩ := Release.rises law x
  obtain ⟨g,sg,_⟩ := shell law row
  obtain ⟨sj,_,h,jj,dh⟩ := shell_bounds law out sg
  obtain ⟨sd,ed,_⟩ := diagonal law row
  obtain ⟨z,mj⟩ := p.product two.1 (norm_square_fixed p sj).1
  obtain ⟨v,pz,_⟩ := powers p (product_axis mj) j
  obtain ⟨u,pd,_⟩ := powers p (norm_square_fixed p sd).1 i
  exact ⟨x,d,g,z,v,u,fx,sg,mj,pz,pd,tail_hot p anc ab sd sj ed le two jj dh mj pz pd⟩

/-- When a,b are positive, T=b/(2a). Decay singles out T<1/2.
    Neither a temperature interval nor a debit law is a premise. -/
theorem sharp (law : ReturnsAt K e f o) : Decays K e f i j ↔ j < i := by
  refine ⟨?_,below law⟩
  intro dec
  obtain ⟨p,anc,_,_⟩ := geometry law
  apply Nat.lt_of_not_ge
  intro le
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  obtain ⟨n,test⟩ := dec _ (mark_add p (depth_unit p) (depth_unit p) two)
  obtain ⟨_,_,_,_,_,_,fx,sg,mj,pz,pd,uv⟩ := obstructed law le two n
  have vu := test n Nat.le.refl _ fx _ _ _ _ _ sg mj pz pd
  exact vu.2 (norm_antisymm p ((norm_test p anc _ _).mp vu.1) uv)

#print axioms Decays
#print axioms marked_power
#print axioms below
#print axioms obstructed
#print axioms sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
