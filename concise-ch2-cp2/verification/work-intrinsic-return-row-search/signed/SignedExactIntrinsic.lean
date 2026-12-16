import SignedExactOverlap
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

/-- A constant row must name the same value as the old one.
    If the unit itself indexed a constant row, its contacts would
    coincide with those of the old row. The zero clause would
    then force every answer, and hence every name, to coincide. -/
theorem hs_exact_index (F : X → X → X) (left : ∀ y, F o y = e)
    (right : ∀ i, F i o = e) (many : ¬ ∀ t, t = e)
    (scale : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j z ↔ F i j = z) :
    let K := fun x y t => F x y = t
    ∀ t, ¬ ConstantRow K e t := by
  intro K
  have value {i t : X} (row : ConstantRow K i t) (j : X) : F i j = e :=
    (row j).trans ((row o).symm.trans (right i))
  intro t row
  have eo : SameRow (Links K) e o := fun j =>
    ⟨fun _ => .inl ⟨e,t,left j,row⟩,fun _ => .inl ⟨e,t,value row j,row⟩⟩
  have constant (i j : X) : F i j = o :=
    (scale i j o).mp ⟨F i j,rfl,.inl ⟨eo,fun _ => Iff.rfl⟩⟩
  have all (i j : X) : Links K i j := .inl ⟨o,e,constant i j,left⟩
  apply many
  intro i
  have ei : SameRow (Links K) e i := fun j => ⟨fun _ => all i j,fun _ => all e j⟩
  exact (hs_exact_closed (K := K) scale (x := o) (y := o) (left o) ei).symm.trans (left o)

/-- If all directional comparisons hold, a blank can cover
    every target while all active inputs are sent to one edge.
    In particular the scale fixing e could send every value to e. -/
theorem hs_exact_fold (sym : ∀ i j, Q i j → Q j i)
    (zero : Origin Q o) (all : ∀ i j, Aligned Q i j) (hit : Q e a) (t : X) :
    am_mul Q e o e t e := by
  let step (b i j : X) := i = o ∨ j = b
  have line (b : X) : LineMotion Q (step b) :=
    ⟨fun _ => ⟨b,.inr rfl⟩,fun _ => ⟨o,.inl rfl⟩,
      fun {_ _} _ k => ⟨fun _ => all k _,fun _ => all k _⟩⟩
  have move : pmv_pair Q (step e) (step a) := by
    refine ⟨line e,line a,?_⟩
    intro i j u v iu jv ij
    rcases iu with rfl|rfl
    · exact (zero j ij).elim
    rcases jv with rfl|rfl
    · exact (zero i (sym i _ ij)).elim
    exact hit
  exact .inr ⟨_,_,move,.inr rfl,.inr rfl⟩

/-- Constant readings at the two sides of the old origin suffice.
    No exchange of other entries is used in this comparison. -/
theorem hs_exact_directions (F G : X → X → X)
    (left : ∀ y, F o y = e) (right : ∀ i, F i o = e)
    (many : ¬ ∀ t, t = e) (next : G o o = e)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun x y t => F x y = t
    let Q := Links K
    c = e ∧ (∀ i j, G i j = F i j) ∧
    Origin Q o ∧ (¬ Origin Q e) ∧ (¬ ∀ i j, Aligned Q i j) := by
  intro K Q
  obtain ⟨ce,same,law⟩ := hs_exact_compare (o := o) F G (left o) next agree
  have scale := (law e).mpr rfl
  have avoid := hs_exact_index F left right many scale
  have zero : Origin Q o := by
    rintro j (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
    · have ez : e = z := (left j).symm.trans h
      cases ez
      exact avoid w r
    have ez : e = z := (right j).symm.trans h
    cases ez
    exact avoid w r
  have live : ¬ Origin Q e := fun h => hs_exact_distinct zero left scale
    (fun t => ⟨fun k => (h t k).elim,fun k => (zero t k).elim⟩)
  refine ⟨ce,same,zero,live,?_⟩
  intro all
  apply live
  intro j edge
  apply avoid e
  intro k
  exact (scale e k e).mp ⟨F e k,rfl,hs_exact_fold
    (fun _ _ r => r.elim Or.inr Or.inl) zero all edge (F e k)⟩

/-- The joint placement test only has to supply access along the
    unit direction. Each step preserves the direction comparisons
    of the first argument, even without reflection of contacts. -/
theorem hs_exact_access (off : ¬ ∀ i j, Aligned Q i j)
    (reach : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ b H J U V, pmv_pair Q H J ∧ H e b ∧ pmv_pair Q U V ∧ U b a) :
    ¬ ∀ t, Aligned Q e t := by
  intro flat
  apply off
  intro i j
  rcases reach j (flat j) with blank|⟨_,_,_,_,_,p,h,q,u⟩
  · exact ⟨j,.inr (fun ⟨k,_,jk⟩ => blank k jk),fun _ => Iff.rfl⟩
  exact (q.1.2.2 u i).mp ((p.1.2.2 h i).mp (hs_exact_flip (flat i)))

/-- When unit readings are symmetric, every constant row is blank.
    A constant row occurring as an answer must be the old origin. -/
theorem hs_exact_origin (F : X → X → X) (left : ∀ y, F o y = e)
    (swap : ∀ i j, F i j = e → F j i = e) (many : ¬ ∀ t, t = e)
    (scale : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o e
      (fun x y t => F x y = t) i j z ↔ F i j = z) :
    let K := fun x y t => F x y = t
    Origin (Links K) o ∧ ∀ i j, KernelEdges K i j ↔ F i j = o := by
  intro K
  have value {i t : X} (row : ConstantRow K i t) (j : X) : F i j = e :=
    (row j).trans ((row o).symm.trans (swap _ _ (left i)))
  have impossible := hs_exact_index F left (fun i => swap _ _ (left i)) many scale
  have blank {i t : X} (row : ConstantRow K i t) : Origin (Links K) i := by
    rintro j (⟨z,w,h,r⟩|⟨z,w,h,r⟩)
    · have ez : e = z := (value row j).symm.trans h
      cases ez
      exact impossible w r
    have ez : e = z := (swap _ _ (value row j)).symm.trans h
    cases ez
    exact impossible w r
  have zero := blank (i := o) (t := e) left
  refine ⟨zero,?_⟩
  intro i j
  constructor
  · rintro ⟨z,w,h,r⟩
    have zo : SameRow (Links K) z o := fun k =>
      ⟨fun hit => (blank r k hit).elim,fun hit => (zero k hit).elim⟩
    exact hs_exact_closed (K := K) scale (x := i) (y := j) h zo
  exact fun h => ⟨o,e,h,left⟩

/-- The old constant row identifies the unit. Reversing a unit
    reading is enough. No value at the unit diagonal, old zero
    reading, distinguished second direction or inequality between
    the two marks is supplied. -/
theorem hs_exact_intrinsic (F G : X → X → X)
    (left : ∀ y, F o y = e) (swap : ∀ i j, F i j = e → F j i = e)
    (many : ¬ ∀ t, t = e) (next : G o o = e)
    (agree : ∀ i j z, hs_rescale (Links (fun x y t => F x y = t)) e o c
      (fun x y t => F x y = t) i j z ↔ G i j = z) :
    let K := fun x y t => F x y = t
    let Q := Links K
    c = e ∧ (∀ i j, G i j = F i j) ∧
    (∀ d, (∀ i j z, hs_rescale Q e o d K i j z ↔ K i j z) ↔ d = e) ∧
    o ≠ e ∧ Origin Q o ∧ (∀ i j, Q i j ↔ F i j = o ∨ F j i = o) ∧
    (¬ ¬ ∃ i j, F i j = o) ∧ (¬ ∀ t, Aligned Q e t) ∧
    (∀ H, pmv_pair Q H Eq → ∀ i j, H i j → SameRow Q i j) := by
  intro K Q
  obtain ⟨ce,same,law⟩ := hs_exact_compare (o := o) F G (left o) next agree
  have scale := (law e).mpr rfl
  obtain ⟨zero,edge⟩ := hs_exact_origin (o := o) F left swap many scale
  have unit : ConstantRow K o e := left
  have live : ¬ Origin Q e := fun h => hs_exact_distinct zero unit scale
    (fun t => ⟨fun k => (h t k).elim,fun k => (zero t k).elim⟩)
  have ne : o ≠ e := fun h => live (h ▸ zero)
  have read (i j : X) : Q i j ↔ F i j = o ∨ F j i = o := by
    constructor
    · exact fun h => h.elim (fun r => .inl ((edge i j).mp r)) (fun r => .inr ((edge j i).mp r))
    exact fun h => h.elim (fun r => .inl ((edge i j).mpr r)) (fun r => .inr ((edge j i).mpr r))
  have existsZero : ¬ ¬ ∃ i j, F i j = o :=
    fun none => live (fun j h => ((read e j).mp h).elim
      (fun eq => none ⟨e,j,eq⟩) (fun eq => none ⟨j,e,eq⟩))
  have single {i j : X} (hit : F i j = o) : ∀ t, K i j t → SameRow Q t o := by
    intro t h
    have eq : t = o := h.symm.trans hit
    cases eq
    exact fun _ => Iff.rfl
  refine ⟨ce,same,law,ne,zero,read,existsZero,?_,?_⟩
  · intro flat
    apply existsZero
    rintro ⟨i,j,h⟩
    exact hs_exact_direction zero unit (x := i) (y := j) h (single h) scale flat
  intro H p i j ij
  rcases hs_exact_split p ij with rows|blank
  · exact rows
  have empty : Origin Q j := by
    intro k jk
    apply existsZero
    rintro ⟨a,b,hit⟩
    have row : SameRow Q o i :=
      fun k => ⟨fun h => (zero k h).elim,fun h => (blank k h).elim⟩
    have answer := hs_exact_closed (K := K) scale (x := a) (y := b) hit row
    have out := (scale a b j).mp ⟨i,answer,hs_exact_product live p ij⟩
    exact zero k ((single hit j out k).mp jk)
  exact fun k => ⟨fun h => (blank k h).elim,fun h => (empty k h).elim⟩

#print axioms hs_exact_index
#print axioms hs_exact_fold
#print axioms hs_exact_directions
#print axioms hs_exact_access
#print axioms hs_exact_origin
#print axioms hs_exact_intrinsic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
