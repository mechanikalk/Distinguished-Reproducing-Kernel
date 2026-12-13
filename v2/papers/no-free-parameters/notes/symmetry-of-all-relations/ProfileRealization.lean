import Results

/-!
One can require a point for each generated profile, in addition to
allowing the profile as a numerical function. Columns are used throughout.
A zero comparison is an incidence. No measure or composition law is needed
for the first obstructions.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Profiles
open LocalBook (Pressure)
open NativeIncidencePlane (Origin)
variable {X : Type} {K : Kernel X}

abbrev Inc (K : Kernel X) (x y : X) := K x y = 0

/-- Closure as literal point profiles even includes the zero function. -/
theorem zero_excludes_geometry (zero : ∃ z, ∀ t, K t z = 0) (e f i : X) :
    ¬ Pressure (Inc K) e f i := by
  intro p
  obtain ⟨o,ho⟩ := p.reflection.origin
  obtain ⟨z,hz⟩ := zero
  exact ho z (hz o)

/-- Two sections suffice. Omit the zero function, and permit any nonzero
multiple as a representative of the resulting column. -/
def ProjectivePairs (K : Kernel X) :=
  ∀ (x y : X) (a b : Rat), (∃ t, a * K t x + b * K t y ≠ 0) →
    ∃ z c, c ≠ (0 : Rat) ∧ ∀ t, K t z = c * (a * K t x + b * K t y)

/-- A nonzero linear combination vanishing at the origin would be
incident with that origin. Hence every two columns are proportional. -/
theorem proportional (complete : ProjectivePairs K) {o : X} (ho : Origin (Inc K) o)
    (x y t : X) : K o y * K t x = K o x * K t y := by
  by_cases eq : K o y * K t x + (-K o x) * K t y = 0
  · grind only
  obtain ⟨z,c,_,hz⟩ := complete x y (K o y) (-K o x) ⟨t,eq⟩
  apply False.elim
  apply ho z
  unfold Inc
  rw [hz]
  grind only

/-- Every nonempty row must meet every column. A fork would then
identify its distinct rows, violating the required row separation. -/
theorem projective_excludes_geometry (complete : ProjectivePairs K) (e f i : X) :
    ¬ Pressure (Inc K) e f i := by
  intro p
  obtain ⟨o,ho⟩ := p.reflection.origin
  obtain ⟨x,y,z,ne,hx,hy⟩ := p.moves.fork p.reflection
  have full (t : X) (hit : K t z = 0) (u : X) : K t u = 0 := by
    have eq := proportional complete ho z u t
    have nz : K o z ≠ 0 := ho z
    grind only
  exact p.separation x y ne (fun u => ⟨fun _ => full y hy u,fun _ => full x hx u⟩) ⟨z,hx⟩

/-- In an affine chart the two coefficients are required to sum to one.
This condition is on the actual columns, without rescaling. -/
def AffinePairs (K : Kernel X) :=
  ∀ x y (a : Rat), ∃ z, ∀ t, K t z = a * K t x + (1-a) * K t y

theorem affine_at_origin (complete : AffinePairs K) {o : X} (ho : Origin (Inc K) o)
    (x y : X) : K o x = K o y := by
  by_cases eq : K o x = K o y
  · exact eq
  have diff : K o y - K o x ≠ 0 := by grind only
  obtain ⟨z,hz⟩ := complete x y (K o y / (K o y - K o x))
  apply False.elim
  apply ho z
  unfold Inc
  rw [hz]
  have cancel := Rat.div_mul_cancel (a := K o y) diff
  grind only

/-- In an affine chart with an origin the diagonal comparison cannot on
its own test point equality unless the chart consists of one point. -/
theorem affine_diagonal_collapse (complete : AffinePairs K) {o : X} (ho : Origin (Inc K) o)
    (recognizes : ∀ x y, K x y = K x x ↔ x = y) (x : X) : o = x :=
  (recognizes o x).mp (affine_at_origin complete ho x o)

theorem affine_recognition_excludes_geometry (complete : AffinePairs K)
    (recognizes : ∀ x y, K x y = K x x ↔ x = y) (e f i : X) :
    ¬ Pressure (Inc K) e f i := by
  intro p
  obtain ⟨o,ho⟩ := p.reflection.origin
  obtain ⟨x,y,_,ne,_⟩ := p.moves.fork p.reflection
  have one := affine_diagonal_collapse complete ho recognizes
  exact ne ((one x).symm.trans (one y))

theorem affine_pair_complete_excludes_geometry (complete : AffinePairs K) {L : Law X}
    (pairs : PairComplete L K) (e f i : X) : ¬ Pressure (Inc K) e f i := by
  refine affine_recognition_excludes_geometry complete (fun x y => ⟨?_,?_⟩) e f i
  · intro eq
    obtain ⟨g,p,_,gx,gy⟩ := (pairs x y x x).mp eq
    exact p.inj (gx.trans gy.symm)
  · rintro rfl
    rfl

private theorem max_exists (f : X → Rat) (a : X) (xs : List X) :
    ∃ m, f a ≤ f m ∧ ∀ t ∈ xs, f t ≤ f m := by
  induction xs with
  | nil => exact ⟨a,by grind only,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,am,h⟩ := ih
    by_cases eq : f x ≤ f m
    · refine ⟨m,am,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact eq
      · exact h t mem
    · refine ⟨x,by grind only,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · grind only
      · have := h t mem
        grind only

/-- On a finite carrier, even the single affine operation 2x-y forces
all columns to coincide. A largest value in any one row cannot increase. -/
theorem finite_extrapolation (xs : List X) (covers : ∀ x, x ∈ xs)
    (extrapolate : ∀ x y, ∃ z, ∀ t, K t z = 2 * K t x - K t y)
    (t x y : X) : K t x = K t y := by
  obtain ⟨m,_,top⟩ := max_exists (K t) t xs
  have same (u : X) : K t u = K t m := by
    obtain ⟨z,hz⟩ := extrapolate m u
    have a := top z (covers z)
    have b := top u (covers u)
    rw [hz] at a
    grind only
  exact (same x).trans (same y).symm

theorem affine_finite_excludes_geometry (complete : AffinePairs K) (xs : List X)
    (covers : ∀ x, x ∈ xs) (e f i : X) : ¬ Pressure (Inc K) e f i := by
  have eq := finite_extrapolation (K := K) xs covers (by
    intro x y
    obtain ⟨z,hz⟩ := complete x y 2
    exact ⟨z,fun t => by rw [hz]; grind only⟩)
  intro p
  obtain ⟨x,y,z,ne,hx,hy⟩ := p.moves.fork p.reflection
  exact p.separation x y ne (fun u =>
    ⟨fun _ => (eq y u z).trans hy,fun _ => (eq x u z).trans hx⟩) ⟨z,hx⟩

/-- An infinite affine chart with a reflection. This is a test of affine
realization alone. No reproducing measure on this chart is asserted. -/
def line (x y : Rat) := 1 + x*y

theorem line_affine : AffinePairs line := by
  intro x y a
  refine ⟨a*x+(1-a)*y,?_⟩
  intro t
  unfold line
  grind only

theorem line_origin : Origin (Inc line) 0 := by
  intro x
  unfold Inc line
  grind only

theorem line_turn : Preserves line (fun x => -x) := by
  intro x y
  unfold line
  grind only

theorem line_no_fork : ¬ Fork (Inc line) := by
  rintro ⟨x,y,z,ne,hx,hy⟩
  unfold Inc line at hx hy
  grind only

theorem line_no_geometry (e f i : Rat) : ¬ Pressure (Inc line) e f i :=
  fun p => line_no_fork (p.moves.fork p.reflection)

#print axioms zero_excludes_geometry
#print axioms proportional
#print axioms projective_excludes_geometry
#print axioms affine_at_origin
#print axioms affine_diagonal_collapse
#print axioms affine_recognition_excludes_geometry
#print axioms affine_pair_complete_excludes_geometry
#print axioms finite_extrapolation
#print axioms affine_finite_excludes_geometry
#print axioms line_affine
#print axioms line_origin
#print axioms line_turn
#print axioms line_no_fork
#print axioms line_no_geometry
end Concise.NativeIncidenceDiagram.SymmetryTest.Profiles
