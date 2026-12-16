import StreamSquare

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

open CycleForms PhaseGrowth

/-- Keep the boost and compact generator in the same coordinates and
    reference metric. Changing to the indefinite form changes both signs. -/
theorem adjoints_by_form (v : Pt F) (x y : P3 F) :
    hh (boost v x) y = hh x (boost v y) ∧
    hh (compact v x) y = -(hh x (compact v y)) ∧
    hhMinus (boost v x) y = -(hhMinus x (boost v y)) ∧
    hhMinus (compact v x) y = hhMinus x (compact v y) :=
  ⟨boost_self v x y,compact_skew v x y,boost_skew_minus v x y,compact_self_minus v x y⟩

theorem paired_product (sa : a† = -a) (sb : b† = -b) (eq : a*b = -𝟙)
    (v w : Pt F) (x : P3 F) :
    compact (sm a v) (compact (sm b w) x) = act (-𝟙) (boost v (boost w x)) := by
  rw [dual_rotation sa,dual_rotation sb,commute,←eq]
  unfold act sm
  dsimp only
  rw [mulA,mulA,mulA]

/-- The actual two tables agree, including the negative chart at a pole.
    The left and right inputs are transported by reciprocal partners. -/
theorem paired_tables (sb : b† = -b) (eq : a*b = -𝟙) (v w : Pt F) :
    compactPoint (sm a v) (sm b w) = compactPoint v w ∧
    negPoint (sm a v) (sm b w) = negPoint v w := by
  have id : h (sm a v) (sm b w) = h v w := by
    rw [h_sm_left,h_sm_right,sb,←mulA,mul_neg,eq]
    fring
  unfold compactPoint negPoint kkMinus
  rw [hyperbolic_chart,hyperbolic_chart,id]
  exact ⟨rfl,rfl⟩

theorem paired_iff (sa : a† = -a) :
    (∀ v w : Pt F, compactPoint (sm a v) (sm b w) = compactPoint v w) ↔ a*b = -𝟙 := by
  constructor
  · intro keep
    have z := congrArg Prod.fst (keep (sm (-𝟙) pe) pe)
    have hz : Q (sm b pe) (sm a (sm (-𝟙) pe)) := by
      apply Q_symm
      apply (Q_iff_kernel _ _).mpr
      rw [kk_up]
      refine z.trans ?_
      change cu (𝟙+h (sm (-𝟙) (pe : Pt F)) pe)=𝟘
      rw [h_sm_left,h_pe]
      fring [pe,cu]
    unfold Q at hz
    rw [h_sm_left,h_sm_right,h_sm_right,h_pe,sa,cjN,cj1] at hz
    refine Eq.trans ?_ hz
    fring [pe]
  intro eq v w
  have sb : b† = -b := by
    have na : a≠𝟘 := fun e => Fld.one_ne_zero (F:=F)
      (by have q := eq; rw [e,zero_mul] at q; exact neg_inj (q.symm.trans neg_zero.symm))
    apply mul_cancel na
    have conj := congrArg (fun z : F => z†) eq
    dsimp only at conj
    rw [cjM,sa,neg_mul,cjN,cj1] at conj
    rw [neg_inj conj,mul_neg,eq,neg_neg]
  exact (paired_tables sb eq v w).1

#print axioms adjoints_by_form
#print axioms paired_product
#print axioms paired_tables
#print axioms paired_iff
end Concise.FieldModel.SectionLimit
