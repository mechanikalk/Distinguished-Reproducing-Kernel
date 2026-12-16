import BalanceColumns
import BalanceArch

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

open SectionArch

/-- Consequences of one doubling, using only closure of norms under
    addition, multiplication and division by live norms. -/
theorem nested_step (hm : Cone m) (hl : Cone l) (nm : m≠𝟘)
    (bal : m+m=u+l) (prod : m*t=u*l) (gap : Cone (u + -l)) :
    Cone (u + -m) ∧ Cone (t + -l) ∧ Cone (m + -t) ∧
    Cone ((u + -l) + -((m + -t)+(m + -t))) := by
  have cut : Cone (u + -m) := by
    apply cone_divide cone_two two_ne
    rw [show two*(u + -m) = u + u + -(m+m) by fring [two],bal]
    exact (show u + -l = u + u + -(u+l) by fring) ▸ gap
  have lift : Cone (t + -l) := by
    apply cone_divide hm nm
    rw [mulD,prod,show u*l + m*(-l) = (u + -m)*l by fring]
    exact cone_prod cut hl
  have sep : Cone (m + -t) := by
    apply cone_divide hm nm
    rw [mulD,mul_neg,prod,show m*m + -(u*l) = (m + -l)*(m + -l) from by
      calc
        _ = m*m + l*l + -((u+l)*l) := by fring
        _ = _ := by rw [←bal]; fring]
    exact cone_sq (by rw [cjA,cjN,cone_fixed hm,cone_fixed hl])
  refine ⟨cut,lift,sep,?_⟩
  rw [show (u + -l) + -((m + -t)+(m + -t)) =
    (u+l) + -(m+m) + ((t + -l)+(t + -l)) by fring,bal,addN,zero_add]
  exact cone_join lift lift

theorem slope_order (hq : Cone q) (small : Cone (𝟙 + -q)) (n : Nat) :
    let s := limitsAt q n
    Cone (s.1 + -s.2) ∧ Cone (𝟙 + -s.1) := by
  induction n with
  | zero =>
    rw [start_slopes]
    exact ⟨small,cone_diff _⟩
  | succ n ih =>
    obtain ⟨hm,_,nm,_,_,prod⟩ := slope_facts hq (n+1)
    obtain ⟨_,hl,_,_,_,old⟩ := slope_facts hq n
    have step := nested_step hm hl nm (next_slope hq n) (prod.trans old.symm) ih.1
    exact ⟨step.2.2.1,cone_chain ih.2 step.1⟩

theorem slope_contract (hq : Cone q) (small : Cone (𝟙 + -q)) (n : Nat) :
    let s := limitsAt q n
    let t := limitsAt q (n+1)
    Cone (s.1 + -t.1) ∧ Cone (t.2 + -s.2) ∧
      Cone ((s.1 + -s.2) + -((t.1 + -t.2)+(t.1 + -t.2))) := by
  obtain ⟨hm,_,nm,_,_,prod⟩ := slope_facts hq (n+1)
  obtain ⟨_,hl,_,_,_,old⟩ := slope_facts hq n
  have step := nested_step hm hl nm (next_slope hq n) (prod.trans old.symm)
    (slope_order hq small n).1
  exact ⟨step.1,step.2.1,step.2.2.2⟩

theorem gap_advances (h : Cone (𝟙 + -((a+𝟙)*b))) (scale : Cone a)
    (contract : Cone (b + -(c+c))) (nc : Cone c) :
    Cone (𝟙 + -((a+𝟙+𝟙)*c)) := by
  rw [show 𝟙 + -((a+𝟙+𝟙)*c) =
    (𝟙 + -((a+𝟙)*b)) + ((a+𝟙)*(b + -(c+c)) + a*c) by fring]
  exact cone_join h (cone_join (cone_prod (cone_join scale cone_one) contract)
    (cone_prod scale nc))

theorem slope_rate (hq : Cone q) (small : Cone (𝟙 + -q)) (n : Nat) :
    let s := limitsAt q n
    Cone (𝟙 + -((SectionArch.mark n + 𝟙)*(s.1 + -s.2))) := by
  induction n with
  | zero =>
    rw [start_slopes,mark_zero]
    change Cone (𝟙 + -((𝟘+𝟙)*(𝟙 + -q)))
    rw [show 𝟙 + -((𝟘+𝟙)*(𝟙 + -q)) = q by fring]
    exact hq
  | succ n ih =>
    exact gap_advances ih (mark_norm F n) (slope_contract hq small n).2.2
      (slope_order hq small (n+1)).1

#print axioms nested_step
#print axioms slope_order
#print axioms slope_contract
#print axioms gap_advances
#print axioms slope_rate
end Concise.FieldModel.SectionBalance
