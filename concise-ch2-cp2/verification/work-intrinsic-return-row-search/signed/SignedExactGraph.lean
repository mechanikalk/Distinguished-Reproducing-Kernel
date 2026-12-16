import SignedExactMotion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidencePlane (Origin Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- For a function there is a single answer at a specified input.
    The coefficient then agrees as a name, with no row conversion. -/
theorem hs_exact_function (F : X → X → X) (unit : ∀ y, F o y = e)
    (returned : ∃ c, ∀ x y z, hs_rescale Q e o c (fun i j k => F i j = k) x y z ↔ F x y = z)
    (d : X) :
    (∀ x y z, hs_rescale Q e o d (fun i j k => F i j = k) x y z ↔ F x y = z) ↔ d = e := by
  have recover {c : X} (same : ∀ x y z,
      hs_rescale Q e o c (fun i j k => F i j = k) x y z ↔ F x y = z) : c = e :=
    (hs_exact_constant (K := fun i j k => F i j = k) unit same o).symm.trans (unit o)
  refine ⟨recover,?_⟩
  obtain ⟨c,same⟩ := returned
  intro de
  have dc := de.trans (recover same).symm
  cases dc
  exact same

/-- A two-sided unit row and one differing value suffice to
    show that its index is blank. No input contact rule is required. -/
theorem hs_exact_blank (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ x, F x o = e) (change : F e e ≠ e) :
    Origin (Links (fun i j k => F i j = k)) o := by
  have impossible (a b : X) (ea : e = a)
      (row : ConstantRow (fun i j k => F i j = k) a b) : False := by
    cases ea
    exact change ((row e).trans ((row o).symm.trans (right e)))
  rintro y (⟨a,b,h,r⟩|⟨a,b,h,r⟩)
  · exact impossible a b ((left y).symm.trans h) r
  exact impossible a b ((right y).symm.trans h) r

/-- Both unit readings and a zero on the unit diagonal. Return
    forces literal unit scale and excludes the collapsed direction. -/
theorem hs_exact_graph (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ x, F x o = e) (diag : F e e = o) (ne : o ≠ e)
    (returned : ∃ c, ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o c
      (fun x y t => F x y = t) i j z ↔ F i j = z) :
    let K := fun x y t => F x y = t
    (∀ d, (∀ i j z, hs_rescale (Links K) e o d K i j z ↔ K i j z) ↔ d = e) ∧
    Origin (Links K) o ∧ Links K e e ∧ (¬ ∀ t, Aligned (Links K) e t) ∧
    (∀ H, pmv_pair (Links K) H Eq → ∀ i j, H i j → SameRow (Links K) i j) := by
  intro K
  have zero := hs_exact_blank F left right (fun h => ne (diag.symm.trans h))
  have first : ConstantRow K o e := left
  have one : ∀ i, K o o i → SameRow (Links K) e i := by
    intro i h
    have eq : e = i := (left o).symm.trans h
    cases eq
    exact fun _ => Iff.rfl
  have single : ∀ i, K e e i → SameRow (Links K) i o := by
    intro i h
    have eq : o = i := diag.symm.trans h
    cases eq
    exact fun _ => Iff.rfl
  have rule := hs_exact_joint zero first one (x := e) (y := e) diag single returned
  exact ⟨hs_exact_function F left returned,zero,.inl ⟨o,e,diag,first⟩,rule.2,
    fun _ p _ _ ij => hs_exact_motion zero first one diag single returned p ij⟩

/-- On a two-valued table with this symmetry, a contact means a
    zero answer. This lemma does not refer to the two geometric faces. -/
theorem hs_exact_binary (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ x, F x o = e) (diag : F e e = o) (ne : o ≠ e)
    (sym : ∀ x y, F x y = F y x) (two : ∀ x y, F x y = o ∨ F x y = e) (x y : X) :
    Links (fun i j k => F i j = k) x y ↔ F x y = o := by
  have get (a b c d : X) (hit : F a b = c)
      (row : ConstantRow (fun i j k => F i j = k) c d) : F a b = o := by
    rcases two a b with h|h
    · exact h
    have eq : e = c := h.symm.trans hit
    cases eq
    exact (ne (diag.symm.trans ((row e).trans ((row o).symm.trans (right e))))).elim
  constructor
  · rintro (⟨c,d,h,r⟩|⟨c,d,h,r⟩)
    · exact get x y c d h r
    exact (sym x y).trans (get y x c d h r)
  exact fun h => .inl ⟨o,e,h,left⟩

/-- A sufficient test for exact return of a binary function. At
    zero every direction is visible. At the unit two appearances
    of one input must share a contact. -/
theorem hs_exact_binary_return (F : X → X → X)
    (two : ∀ x y, F x y = o ∨ F x y = e)
    (zero : Origin Q o) (loop : Q e e)
    (blank : ∀ z, (∀ k, Aligned Q k z) → z = o)
    (unit : ∀ z, SameRow Q e z → z = e) (x y z : X) :
    hs_rescale Q e o e (fun i j k => F i j = k) x y z ↔ F x y = z := by
  refine ⟨?_,hs_exact_retain (K := fun i j k => F i j = k)⟩
  rintro ⟨u,h,⟨eo,_⟩|⟨H,J,p,ee,uz⟩⟩
  · exact (zero e ((eo e).mp loop)).elim
  rcases two x y with xo|xe
  · have uo : u = o := h.symm.trans xo
    have oz : H o z := uo ▸ uz
    exact xo.trans (blank z (fun k =>
      (p.1.2.2 oz k).mp ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ => Iff.rfl⟩)).symm
  have ue : u = e := h.symm.trans xe
  have ez : H e z := ue ▸ uz
  obtain ⟨b,eb⟩ := p.2.1.1 e
  have al : Aligned Q e z := (p.1.2.2 ez e).mp ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  obtain ⟨a,rfl|none,az⟩ := al
  · exact xe.trans (unit z az).symm
  exact (none ⟨b,p.2.2 ee eb loop,(az b).mpr (p.2.2 ez eb loop)⟩).elim

#print axioms hs_exact_function
#print axioms hs_exact_blank
#print axioms hs_exact_graph
#print axioms hs_exact_binary
#print axioms hs_exact_binary_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
