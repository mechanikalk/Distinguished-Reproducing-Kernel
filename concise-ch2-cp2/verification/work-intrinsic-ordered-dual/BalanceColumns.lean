import BalanceCone
import BalancePower

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open SectionPower

noncomputable section
/-- Two slopes of the actual dyadic columns, upper first. -/
def limitsAt (q : F) (n : Nat) : Pt F :=
  let w := coeffs q n
  (w.1*Fld.inv w.2, (q*w.2)*Fld.inv w.1)
end

theorem col_live (hq : Cone q) (n : Nat) :
    let w := coeffs q n
    Cone w.1 ∧ Cone w.2 ∧ w.1 ≠ 𝟘 ∧ w.2 ≠ 𝟘 := by
  induction n with
  | zero => exact ⟨cone_one,cone_one,Fld.one_ne_zero,Fld.one_ne_zero⟩
  | succ n ih =>
    obtain ⟨a,b,na,nb⟩ := ih
    have aa := cone_prod a a
    have bb := cone_prod hq (cone_prod b b)
    have ab := cone_prod a b
    exact ⟨cone_join aa bb,cone_join ab ab,cone_strict aa bb (mul_ne na na),
      cone_strict ab ab (mul_ne na nb)⟩

theorem slope_facts (hq : Cone q) (n : Nat) :
    let w := coeffs q n
    let r := limitsAt q n
    Cone r.1 ∧ Cone r.2 ∧ r.1 ≠ 𝟘 ∧ w.2*r.1=w.1 ∧ w.1*r.2=q*w.2 ∧ r.1*r.2=q := by
  intro w r
  obtain ⟨a,b,na,nb⟩ := col_live hq n
  have j := cone_inv a (mulI na)
  have k := cone_inv b (mulI nb)
  have hi : w.2*r.1=w.1 := by
    change w.2*(w.1*Fld.inv w.2)=w.1
    rw [mul_left_comm,mulI nb,mul1]
  have lo : w.1*r.2=q*w.2 := by
    change w.1*((q*w.2)*Fld.inv w.1)=q*w.2
    rw [mul_left_comm,mulI na,mul1]
  refine ⟨cone_prod a k,cone_prod (cone_prod hq b) j,?_,hi,lo,?_⟩
  · intro h
    exact na (hi.symm.trans (by rw [h,mul_zero]))
  apply mul_cancel nb
  change w.2*(r.1*r.2)=w.2*q
  rw [← mulA,hi,lo,mulC]

theorem start_slopes (q : F) : limitsAt q 0 = (𝟙,q) := by
  have e := mulI (F:=F) Fld.one_ne_zero
  change (𝟙*Fld.inv (𝟙 : F), q*𝟙*Fld.inv 𝟙) = _
  rw [e,mul1,show Fld.inv (𝟙 : F) = 𝟙 from (one_mul _).symm.trans e,mul1]

theorem dyadic_slopes (hq : Cone q) (n : Nat) :
    let A := stepIter q (2^n) pe
    let B := stepIter q (2^n) pf
    A.1 ≠ 𝟘 ∧ B.1 ≠ 𝟘 ∧ B.1*(limitsAt q n).1=B.2 ∧ A.1*(limitsAt q n).2=A.2 := by
  obtain ⟨_,_,na,nb⟩ := col_live hq n
  obtain ⟨_,_,_,hi,lo,_⟩ := slope_facts hq n
  obtain ⟨aa,bb⟩ := section_columns q n
  rw [aa,bb]
  exact ⟨na,nb,hi,lo⟩

/-- Doubling the number of applications takes the arithmetic mean
    at the top. The other slope is then forced by the exact product. -/
theorem next_slope (hq : Cone q) (n : Nat) :
    (limitsAt q (n+1)).1 + (limitsAt q (n+1)).1 =
      (limitsAt q n).1 + (limitsAt q n).2 := by
  let a := (coeffs q n).1
  let b := (coeffs q n).2
  let u := (limitsAt q n).1
  let l := (limitsAt q n).2
  let m := (limitsAt q (n+1)).1
  obtain ⟨_,_,na,nb⟩ := col_live hq n
  obtain ⟨_,_,_,hi,lo,_⟩ := slope_facts hq n
  have next : (a*b+a*b)*m=a*a+q*(b*b) := (slope_facts hq (n+1)).2.2.2.1
  apply mul_cancel (mul_ne na nb)
  change a*b*(m+m)=a*b*(u+l)
  calc
    _ = (a*b+a*b)*m := by fring
    _ = a*(b*u)+b*(a*l) := by rw [next,show b*u=a from hi,show a*l=q*b from lo]; fring
    _ = _ := by fring

#print axioms limitsAt
#print axioms col_live
#print axioms slope_facts
#print axioms start_slopes
#print axioms dyadic_slopes
#print axioms next_slope
end Concise.FieldModel.SectionBalance
