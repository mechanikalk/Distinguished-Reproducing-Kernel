import SignedExactSingle
import ReturnOrderLogic

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- Comparing the entire sets of possible readings detects equivalence.
    No decision of either proposition or selection of a bit is required. -/
theorem hs_exact_profile (s : rax_solution Q e K L) (Z W : Prop) :
    (Z ↔ W) ↔ ∀ x, ReadsBit K Z x ↔ ReadsBit L W x := by
  have same (x : X) : ReadsBit K W x ↔ ReadsBit L W x :=
    rbit_agree (rax_solution_iff.mp s)
  constructor
  · intro h x
    refine Iff.trans ?_ (same x)
    exact ⟨fun r => ⟨r.1,h.symm.trans r.2⟩,fun r => ⟨r.1,h.trans r.2⟩⟩
  intro h
  have onK (x : X) := (h x).trans (same x).symm
  constructor
  · intro z
    obtain ⟨x,r,u⟩ := (hs_exact_verified s Z).1.mpr z
    exact ((onK x).mp r).2.mpr u
  intro w
  obtain ⟨x,r,u⟩ := (hs_exact_verified s W).1.mpr w
  exact ((onK x).mpr r).2.mpr u

/-- The endpoints can use different numbers and orders of recordings. -/
theorem hs_exact_profile_chain (s : rax_solution Q e K L) {Z W T U : Prop}
    (c : pure_chain K L Z T) (d : pure_chain K L W U) :
    (Z ↔ W) ↔ ∀ x, ReadsBit K T x ↔ ReadsBit L U x := by
  have left := au_chain_iff (rax_solution_iff.mp s) c
  have right := au_chain_iff (rax_solution_iff.mp s) d
  refine Iff.trans ?_ (hs_exact_profile s T U)
  exact ⟨fun h => left.trans (h.trans right.symm),fun h => left.symm.trans (h.trans right)⟩

/-- Characterize precisely the contexts that preserve agreement on
    this single pair of tables. This includes both recording operations. -/
theorem hs_exact_context (s : rax_solution Q e K L) (C : Prop → Prop) :
    (∀ Z W, (∀ x, ReadsBit K Z x ↔ ReadsBit L W x) →
      ∀ x, ReadsBit K (C Z) x ↔ ReadsBit L (C W) x) ↔
    ∀ Z W, (Z ↔ W) → (C Z ↔ C W) := by
  constructor
  · exact fun h Z W r => (hs_exact_profile s (C Z) (C W)).mpr
      (h Z W ((hs_exact_profile s Z W).mp r))
  exact fun h Z W r => (hs_exact_profile s (C Z) (C W)).mp
    (h Z W ((hs_exact_profile s Z W).mpr r))

/-- If every predicate on propositions is allowed to probe the
    readings, identity itself is one of the available tests. -/
theorem hs_exact_all_contexts (s : rax_solution Q e K L) (Z W : Prop) :
    Z = W ↔ ∀ (C : Prop → Prop) x, ReadsBit K (C Z) x ↔ ReadsBit L (C W) x := by
  constructor
  · rintro rfl C
    exact (hs_exact_profile s (C Z) (C Z)).mp Iff.rfl
  intro h
  exact ((hs_exact_profile s (Z = Z) (Z = W)).mpr (h (fun T => Z = T))).mp rfl

/-- Requiring unrestricted substitution on even one solution has
    the full strength of identifying logically equivalent propositions. -/
theorem hs_exact_substitution (s : rax_solution Q e K L) :
    (∀ Z W, (∀ x, ReadsBit K Z x ↔ ReadsBit L W x) →
      ∀ (C : Prop → Prop) x, ReadsBit K (C Z) x ↔ ReadsBit L (C W) x) ↔
    ∀ Z W : Prop, (Z ↔ W) → Z = W := by
  constructor
  · exact fun h Z W r => (hs_exact_all_contexts s Z W).mpr
      (h Z W ((hs_exact_profile s Z W).mp r))
  exact fun h Z W r => (hs_exact_all_contexts s Z W).mp
    (h Z W ((hs_exact_profile s Z W).mpr r))

/-- With distinct axial names, two actual readings are literally
    the same point precisely when their propositions are equivalent. -/
theorem hs_exact_logic_points (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ o, Origin Q o ∧
      (∀ (Z : Prop) x, ¬ Z → (ReadsBit K Z x ↔ x = o) ∧ (ReadsBit L Z x ↔ x = o)) ∧
      ∀ (Z W : Prop) x y, ReadsBit K Z x → ReadsBit L W y → ((Z ↔ W) ↔ x = y) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨zero,one⟩ := hs_exact_bit_names w pin s k l (F := K) (.inl rfl)
  have ne : ¬ o = e := by
    intro h
    subst o
    exact am_one_live w am_refl
  have no (Z : Prop) (x : X) (n : ¬ Z) : ReadsBit K Z x ↔ x = o := by
    constructor
    · rintro ⟨r|r,b⟩
      · exact (zero x).mp r
      exact (n (b.mpr r)).elim
    intro xo
    exact ⟨.inl ((zero x).mpr xo),⟨fun z => (n z).elim,
      fun h => (ne (xo.symm.trans ((one x).mp h))).elim⟩⟩
  have agree (Z : Prop) := (hs_exact_profile s Z Z).mp Iff.rfl
  refine ⟨o,ra_origin w,fun Z x n => ⟨no Z x n,(agree Z x).symm.trans (no Z x n)⟩,?_⟩
  intro Z W x y r t
  have b := (agree W y).mpr t
  constructor
  · intro eq
    rcases r.1 with z|u
    · have n : ¬ Z := fun h => ne (((zero x).mp z).symm.trans ((one x).mp (r.2.mp h)))
      exact ((no Z x n).mp r).trans ((no W y (fun h => n (eq.mpr h))).mp b).symm
    exact ((one x).mp u).trans ((one y).mp (b.2.mp (eq.mp (r.2.mpr u)))).symm
  intro xy
  subst y
  exact r.2.trans b.2.symm

/-- A surviving failure suffices after any finite deletion. The
    universal and False both read at exactly the same zero point.
    Asking for all contexts to agree retains the literal equality test. -/
theorem hs_exact_mixed (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      ∀ (A : Type) (p : A → Prop) (xs : List A), (∃ b, b ∉ xs ∧ ¬ p b) →
        let Z := ∀ a, a ∉ xs → p a
        (∀ x, (ReadsBit K Z x ↔ x = o) ∧ (ReadsBit L False x ↔ x = o)) ∧
        ((∀ (C : Prop → Prop) x, ReadsBit K (C Z) x ↔ ReadsBit L (C False) x) ↔ Z = False) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,z,no,_⟩ := hs_exact_logic_points s pin
  refine ⟨e,o,K,L,s,pin,z,?_⟩
  intro A p xs fails Z
  obtain ⟨b,free,miss⟩ := fails
  have n : ¬ Z := fun g => miss (g b free)
  exact ⟨fun x => ⟨(no Z x n).1,(no False x id).2⟩,(hs_exact_all_contexts s Z False).symm⟩

#print axioms hs_exact_profile
#print axioms hs_exact_profile_chain
#print axioms hs_exact_context
#print axioms hs_exact_all_contexts
#print axioms hs_exact_substitution
#print axioms hs_exact_logic_points
#print axioms hs_exact_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
