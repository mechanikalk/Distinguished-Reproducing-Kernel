import NativePositiveSolution

/-!
The exact extra role of rigidity. LocalData already supplies the pencil grid,
diagonal crossing, rise, shear, reflection, projection and sparse limit tests.
The kernel comparison below allows any value type, including tuples of readings.
-/
namespace Concise.NativeIncidenceDiagram.RelationalSymmetry
open LocalBook (Pressure pressure_iff three_iff repairs_ground)

variable {X A : Type} {Q : X → X → Prop} {K : X → X → A} {e f i : X}

/-- The paper's three requirements are equivalent to local geometry together
with triviality of the pointwise stabilizer of the three marks. -/
theorem pressure_iff_local_rigidity :
    Pressure Q e f i ↔ LocalData Q e f i ∧ MarkedRigidity Q e f i := by
  apply (pressure_iff.trans (three_iff.trans repairs_ground)).trans
  exact ⟨fun ⟨sep,g⟩ => ⟨g,g.rigidity_iff.mpr sep⟩,
    fun ⟨g,rigid⟩ => ⟨g.rigidity_iff.mp rigid,g⟩⟩

/-- With the local geometry fixed, rigidity excludes precisely the rectangles. -/
theorem rigidity_iff_no_box (g : LocalData Q e f i) :
    MarkedRigidity Q e f i ↔ ¬ Box Q :=
  g.rigidity_iff.trans g.separation_iff

/-- A permutation fixing all three distinguished points individually. -/
structure FixesMarks (u : X → X) (e f i : X) : Prop where
  inj : ∀ {x y}, u x = u y → x = y
  onto : ∀ y, ∃ x, u x = y
  first : u e = e
  second : u f = f
  third : u i = i

def KernelRigid (K : X → X → A) (e f i : X) :=
  ∀ u : X → X, FixesMarks u e f i → (∀ x y, K (u x) (u y) = K x y) → u = id

/-- On four points the fourth image is forced by injectivity alone. -/
theorem four_fixed_pointwise {u : Bool × Bool → Bool × Bool}
    (inj : ∀ {x y}, u x = u y → x = y)
    (a : u (false,false) = (false,false))
    (b : u (true,false) = (true,false))
    (c : u (false,true) = (false,true)) (x : Bool × Bool) : u x = x := by
  match x with
  | (false,false) => exact a
  | (true,false) => exact b
  | (false,true) => exact c
  | (true,true) =>
    match p : u (true,true) with
    | (false,false) => exact absurd (inj (p.trans a.symm)) (by decide)
    | (true,false) => exact absurd (inj (p.trans b.symm)) (by decide)
    | (false,true) => exact absurd (inj (p.trans c.symm)) (by decide)
    | (true,true) => exact rfl

/-- This holds for every incidence table, even a table with rectangles. -/
theorem four_marked_rigidity (R : Bool × Bool → Bool × Bool → Prop) :
    MarkedRigidity R (false,false) (true,false) (false,true) :=
  fun r a b c => funext (four_fixed_pointwise r.inj a b c)

theorem four_kernel_rigid (M : Bool × Bool → Bool × Bool → A) :
    KernelRigid M (false,false) (true,false) (false,true) :=
  fun _ g _ => funext (four_fixed_pointwise g.inj g.first g.second g.third)

/-- A marked incidence symmetry may lose information about full kernel values.
For sufficiency we require it to preserve them. -/
theorem pressure_of_kernel_rigid (g : LocalData Q e f i)
    (lift : ∀ r : Relabel Q Q, r.send e = e → r.send f = f → r.send i = i →
      ∀ x y, K (r.send x) (r.send y) = K x y)
    (rigid : KernelRigid K e f i) : Pressure Q e f i := by
  refine pressure_iff_local_rigidity.mpr ⟨g,?_⟩
  intro r he hf hi
  exact rigid r.send ⟨r.inj,r.onto,he,hf,hi⟩ (lift r he hf hi)

/-- If incidence asks one fixed question of a kernel value (for example,
whether it vanishes), kernel symmetries automatically preserve incidence.
The reverse implication in 'lift' involves only the marked stabilizer. -/
theorem pressure_iff_local_kernel_rigid (test : A → Prop)
    (reads : ∀ x y, Q x y ↔ test (K x y))
    (lift : ∀ r : Relabel Q Q, r.send e = e → r.send f = f → r.send i = i →
      ∀ x y, K (r.send x) (r.send y) = K x y) :
    Pressure Q e f i ↔ LocalData Q e f i ∧ KernelRigid K e f i := by
  constructor
  · intro h
    obtain ⟨g,rigid⟩ := pressure_iff_local_rigidity.mp h
    refine ⟨g,?_⟩
    intro u hu sym
    have edge (x y : X) : Q x y ↔ Q (u x) (u y) := by
      rw [reads,reads,sym]
    exact rigid ⟨u,hu.inj,hu.onto,edge⟩ hu.first hu.second hu.third
  · exact fun ⟨g,rigid⟩ => pressure_of_kernel_rigid g lift rigid

#print axioms pressure_iff_local_rigidity
#print axioms rigidity_iff_no_box
#print axioms four_fixed_pointwise
#print axioms four_marked_rigidity
#print axioms four_kernel_rigid
#print axioms pressure_of_kernel_rigid
#print axioms pressure_iff_local_kernel_rigid
end Concise.NativeIncidenceDiagram.RelationalSymmetry
