import SignedSectionFamily

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L U V : X → X → X → Prop} {R S T : X → X → Prop}
variable {sign : Bool} {a' b' c' d' i' j' k' l' u' v' x' y' z' : X}

/-- Return a row of R by applying the change to both inputs.
    Equality of the occupied positions is the entire test. -/
def hs_section_read (R S : X → X → Prop) (a b : X) :=
  ∀ k u v, S a u → S k v → (R b k ↔ R u v)

theorem hs_section_all (w : rw_marked Q e o f M D P) :
    rf_reproduce Q S a b ↔ ∀ R, hs_sections Q R → hs_section_read R S a b := by
  constructor
  · intro h R sec k u v au kv
    exact (hs_section_link w).mp (h au kv) R sec
  intro h k u v au kv
  exact (hs_section_link w).mpr (fun R sec => h R sec k u v au kv)

/-- For a total change with a returning row, testing one nonempty
    admissible predicate is already complete. -/
theorem hs_section_one (w : rw_marked Q e o f M D P) (s : hs_sections Q R)
    (live : ∃ i j, R i j) (total : ∀ i, ∃ j, S i j)
    (found : ∃ u, rf_reproduce Q S a u) :
    hs_section_read R S a b ↔ rf_reproduce Q S a b := by
  refine ⟨?_,fun h => (hs_section_all w).mp h R s⟩
  intro test
  obtain ⟨u,h⟩ := found
  obtain ⟨i,ai⟩ := total a
  have eq : SameRow Q b u := by
    apply hs_section_separates w s live
    intro k
    obtain ⟨j,kj⟩ := total k
    exact (test k i j ai kj).trans ((hs_section_all w).mp h R s k i j ai kj).symm
  apply (hs_section_all w).mpr
  intro T t k l m al km
  obtain ⟨p,col⟩ := t.1 k
  have same := (col b).trans ((eq p).trans (col u).symm)
  exact same.trans ((hs_section_all w).mp h T t k l m al km)

theorem hs_chart_read_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y a : X) :
    ∃ b, rf_reproduce Q (hs_chart_action Q e o sign x y) a b := by
  obtain ⟨x',h⟩ := hs_sign_total w sign x
  obtain ⟨c,p,_⟩ := (ac_total w x' y).1
  have rc : Aligned Q e c := by
    obtain ⟨_,_,_,_,_,qq,qd⟩ := p
    exact am_closed w qd (am_closed w qq (ad_axis w qq))
  obtain ⟨b,cb,_⟩ := am_total w rc a
  have rule := (rax_admission w).mp (hs_label_admitted w)
  exact ⟨b,(hs_chart_read w h).mpr ((raq_second w (raq_link w) rule p).mpr cb)⟩

theorem hs_chart_one (w : rw_marked Q e o f M D P) (s : hs_sections Q R)
    (live : ∃ i j, R i j) :
    hs_section_read R (hs_chart_action Q e o sign x y) a b ↔
      rf_reproduce Q (hs_chart_action Q e o sign x y) a b :=
  hs_section_one w s live (hs_chart_total w sign x y) (hs_chart_read_total w sign x y a)

theorem hs_section_compact (w : rw_marked Q e o f M D P) (s : hs_sections Q R)
    (live : ∃ i j, R i j) :
    hs_section_read R (hs_chart_action Q e o true x y) e z ↔ ac_compact Q e o x y z :=
  (hs_chart_one w s live).trans (hs_chart_compact w)

theorem hs_section_partner (w : rw_marked Q e o f M D P) (s : hs_sections Q R)
    (live : ∃ i j, R i j) :
    ((Origin Q z ∧ hs_section_read R (hs_chart_action Q e o false x y) e z) ∨
      hs_section_read R (hs_chart_action Q e o false x y) z e) ↔ ac_partner Q e o x y z := by
  apply Iff.trans _ (hs_chart_partner w)
  constructor
  · rintro (⟨oz,p⟩|p)
    · exact .inl ⟨oz,(hs_chart_one w s live).mp p⟩
    exact .inr ((hs_chart_one w s live).mp p)
  rintro (⟨oz,p⟩|p)
  · exact .inl ⟨oz,(hs_chart_one w s live).mpr p⟩
  exact .inr ((hs_chart_one w s live).mpr p)

/-- The same predicate works for every position and both signs.
    No chart, table or action is used to specify which predicates qualify. -/
theorem hs_section_return :
    rax_solution Q e K L ↔ ∃ o f M D P R, rw_marked Q e o f M D P ∧
      hs_sections Q R ∧ (∃ i j, R i j) ∧
      (∀ x y z, K x y z ↔ hs_section_read R (hs_chart_action Q e o true x y) e z) ∧
      (∀ x y z, L x y z ↔
        (Origin Q z ∧ hs_section_read R (hs_chart_action Q e o false x y) e z) ∨
          hs_section_read R (hs_chart_action Q e o false x y) z e) := by
  apply (rax_solution_iff.trans au_criterion).trans
  constructor
  · rintro ⟨o,f,M,D,P,w,k,l⟩
    obtain ⟨R,s,live⟩ := hs_sections_exist w
    exact ⟨o,f,M,D,P,R,w,s,live,
      fun x y z => (k x y z).trans (hs_section_compact w s live).symm,
      fun x y z => (l x y z).trans (hs_section_partner w s live).symm⟩
  rintro ⟨o,f,M,D,P,R,w,s,live,k,l⟩
  exact ⟨o,f,M,D,P,w,fun x y z => (k x y z).trans (hs_section_compact w s live),
    fun x y z => (l x y z).trans (hs_section_partner w s live)⟩

#print axioms hs_section_read
#print axioms hs_section_all
#print axioms hs_section_one
#print axioms hs_chart_read_total
#print axioms hs_chart_one
#print axioms hs_section_compact
#print axioms hs_section_partner
#print axioms hs_section_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
