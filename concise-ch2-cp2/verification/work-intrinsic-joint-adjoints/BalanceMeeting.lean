import BalanceError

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

/-- Every represented root lies between both actual column readings. -/
theorem root_enclosed (hq : Cone q) (small : Cone (𝟙 + -q)) (nq : q ≠ 𝟘)
    (hp : Cone p) (sq : p*p=q) : Between q p := by
  have np : p≠𝟘 := by intro h; exact nq (sq.symm.trans (by rw [h,zero_mul]))
  intro n
  let u := (limitsAt q n).1
  let l := (limitsAt q n).2
  obtain ⟨hu,hl,nu,_,_,prod⟩ := slope_facts hq n
  have gap := (slope_order hq small n).1
  have ul : u*l=p*p := prod.trans sq.symm
  constructor
  · apply cone_divide (cone_join hp hl) (cone_strict hp hl np)
    change Cone ((p+l)*(p + -l))
    rw [show (p+l)*(p + -l) = p*p + -(l*l) by fring,←ul,
      show u*l + -(l*l) = (u + -l)*l by fring]
    exact cone_prod gap hl
  apply cone_divide (cone_join hu hp) (cone_strict hu hp nu)
  change Cone ((u+p)*(u + -p))
  rw [show (u+p)*(u + -p) = u*u + -(p*p) by fring,←ul,
    show u*u + -(u*l) = (u + -l)*u by fring]
  exact cone_prod gap hu

theorem meeting_unique (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (hq : Cone q) (small : Cone (𝟙 + -q)) (nq : q ≠ 𝟘)
    (first : Between q p) (second : Between q t) : p=t := by
  obtain ⟨hp,sq⟩ := meeting_root uniq hq small first
  obtain ⟨ht,tt⟩ := meeting_root uniq hq small second
  exact cone_forces hp ht (fun h => nq (sq.symm.trans (by rw [h,zero_mul]))) (sq.trans tt.symm)

theorem slope_later (hq : Cone q) (small : Cone (𝟙 + -q))
    {i j : Nat} (le : i ≤ j) :
    Cone ((limitsAt q j).2 + -(limitsAt q i).2) ∧
    Cone ((limitsAt q i).1 + -(limitsAt q j).1) := by
  induction le with
  | refl => exact ⟨cone_diff _,cone_diff _⟩
  | @step j _ ih =>
    obtain ⟨hi,lo,_⟩ := slope_contract hq small j
    exact ⟨cone_chain lo ih.1,cone_chain ih.2 hi⟩

/-- Every finite initial segment already has an internal witness. -/
theorem finite_meeting (hq : Cone q) (small : Cone (𝟙 + -q)) (j : Nat) :
    ∃ p : F, Cone p ∧ ∀ i, i ≤ j →
      Cone (p + -(limitsAt q i).2) ∧ Cone ((limitsAt q i).1 + -p) := by
  refine ⟨(limitsAt q j).2,(slope_facts hq j).2.1,?_⟩
  intro i le
  obtain ⟨lo,hi⟩ := slope_later hq small le
  exact ⟨lo,cone_chain hi (slope_order hq small j).1⟩

#print axioms root_enclosed
#print axioms meeting_unique
#print axioms slope_later
#print axioms finite_meeting
end Concise.FieldModel.SectionBalance
