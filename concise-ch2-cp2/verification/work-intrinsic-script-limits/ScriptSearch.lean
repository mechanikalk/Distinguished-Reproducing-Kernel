import ModReturnPair
import BoundSearch

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Seed Direction Generation Continuity AreaLaw
variable {X : Type} {K : X → X → X → Prop} {e f o : X} {S : X → Prop}

/-- Reports already preclude a point outside the least radial fixed state.
    This does not require choosing or assembling a sequence of witnesses. -/
theorem generated_dense (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) (x : X) :
    ¬ ¬ Range.Generated K x := by
  obtain ⟨_,_,row,_⟩ := Release.rises r x
  exact fun no => Release.bound_mark_reports r h (Temperature.diagonal r row).1
    (fun bound => no ((Range.reach_iff r row).mpr bound))

theorem fixed_dense (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (fix : Range.Fixed K S) (x : X) : ¬ ¬ S x :=
  fun no => generated_dense r h x fun hx => no ((Range.generated_iff r).mp hx S fix)

/-- Every stable predicate holding throughout a radial fixed state
    already holds on the whole carrier. -/
theorem fixed_test (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (fix : Range.Fixed K S) (P : X → Prop) (stable : ∀ x, (¬ ¬ P x) → P x) :
    (∀ x, S x → P x) ↔ ∀ x, P x :=
  ⟨fun test x => stable x fun no => fixed_dense r h fix x (fun sx => no (test x sx)),
    fun all x _ => all x⟩

/-- Among predicates stable under double negation, the entire carrier
    is the unique nonempty radial fixed state. -/
theorem stable_fixed (r : ReturnsAt K e f o) (h : Repeat.Reports K e o)
    (stable : ∀ x, (¬ ¬ S x) → S x) :
    Range.Fixed K S ↔ ∀ x, S x := by
  constructor
  · intro fix
    exact (fixed_test r h fix S stable).mp (fun _ sx => sx)
  intro all
  exact (Range.fixed_iff r).mpr ⟨⟨o,all o⟩,fun x _ _ _ => all x,fun _ _ z _ _ _ => all z⟩

theorem unique_stable (r : ReturnsAt K e f o) (h : Repeat.Reports K e o) :
    Range.Unique K ↔ ∀ x, (¬ ¬ Range.Generated K x) → Range.Generated K x :=
  ⟨fun u x _ => (Range.unique_iff r).mp u x,
    fun s => (Range.unique_iff r).mpr ((stable_fixed r h s).mp (Range.generated_fixed r))⟩

/-- With script reproduction, unrestricted radial uniqueness is exactly
    the ability to exhibit a true bit whenever one cannot rule it out. -/
theorem unique_markov (p : Repeat.Law K e f o) :
    Range.Unique K ↔
      ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true :=
  (Range.unique_bound ((Repeat.criterion K).mp p).1).trans (Release.bound_iff_markov p)

theorem unique_search (p : Repeat.Law K e f o) :
    Range.Unique K ↔
      ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true :=
  (Range.unique_bound ((Repeat.criterion K).mp p).1).trans (Release.bound_iff_search p)

theorem early_markov (p : Repeat.Law K e f o) :
    Range.Early K (Range.Unique K) ↔
      ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true :=
  (Range.early_unique ((Repeat.criterion K).mp p).1).trans (Release.bound_iff_markov p)

theorem early_search (p : Repeat.Law K e f o) :
    Range.Early K (Range.Unique K) ↔
      ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true :=
  (Range.early_unique ((Repeat.criterion K).mp p).1).trans (Release.bound_iff_search p)

/-- Every reproduced table has the same logical cost of radial uniqueness.
    The equivalence itself is recorded even when uniqueness is unavailable. -/
theorem search_iterate (p : Repeat.Law K e f o) :
    let search := ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true
    let markov := ∀ bits : Nat → Bool, ¬ ¬ (∃ n, bits n=true) → ∃ n, bits n=true
    ∃ A : Nat → X → X → X → Prop, A 0 = K ∧ ∀ n,
      A n.succ = Common.Shared (A n) e ∧ Agree K (A n) ∧ Repeat.Law (A n) e f o ∧
      (∀ bits : Nat → Bool, (∀ j, bits j=false) ∨ ¬ (∀ j, bits j=false)) ∧
      (Range.Unique (A n) ↔ search) ∧ (Range.Unique (A n) ↔ markov) ∧
      (Range.Early (A n) (Range.Unique (A n)) ↔ search) ∧
      (Range.Early (A n) (Range.Unique (A n)) ↔ markov) ∧
      Range.Early (A n) ((Range.Unique (A n) ↔ search) ∧ (Range.Unique (A n) ↔ markov)) := by
  intro search markov
  obtain ⟨A,first,all⟩ := Repeat.iterate p
  refine ⟨A,first,?_⟩
  intro n
  obtain ⟨next,same,law,_⟩ := all n
  have r := ((Repeat.criterion _).mp law).1
  exact ⟨next,same,law,Repeat.obstruction law,unique_search law,unique_markov law,
    early_search law,early_markov law,(Range.early_iff r _).mpr ⟨unique_search law,unique_markov law⟩⟩

#print axioms generated_dense
#print axioms fixed_dense
#print axioms fixed_test
#print axioms stable_fixed
#print axioms unique_stable
#print axioms unique_markov
#print axioms unique_search
#print axioms early_markov
#print axioms early_search
#print axioms search_iterate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
