import NativePositiveSolution
import Init.Data.Rat

/-!
Test the proposed symmetry law before using geometry. A presentation specifies
its primitive relationships independently of numerical kernel values. We also
allow the largest possible enlargement by relations invariant under *all* its
automorphisms, at any small arity. A relation may include the moving frame.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest
variable {X : Type}

abbrev Law (X : Type) := (X → X) → Prop
abbrev Kernel (X : Type) := X → X → Rat

structure Perm (g : X → X) : Prop where
  inj : ∀ {x y}, g x = g y → x = y
  onto : ∀ y, ∃ x, g x = y

theorem perm_of_twice {j : X → X} (twice : ∀ x, j (j x) = x) : Perm j :=
  ⟨fun {x y} h => (twice x).symm.trans ((congrArg j h).trans (twice y)),
   fun x => ⟨j x,twice x⟩⟩

/-- Fixed counting measure. The list must include each site exactly once.
There is no division or change of scale in the output. -/
def square (sites : List X) (K : Kernel X) : Kernel X :=
  fun x y => (sites.map (fun z => K x z * K z y)).sum

def Reproduces (sites : List X) (K : Kernel X) :=
  sites.Nodup ∧ (∀ x, x ∈ sites) ∧ square sites K = K

def Preserves (K : Kernel X) (g : X → X) := ∀ x y, K (g x) (g y) = K x y

def Invariant (L : Law X) {I : Type} (R : (I → X) → Prop) :=
  ∀ g, Perm g → L g → ∀ t, R t ↔ R (fun j => g (t j))

def AllRelations (L : Law X) (g : X → X) :=
  ∀ (I : Type) (R : (I → X) → Prop), Invariant L R →
    ∀ t, R t ↔ R (fun j => g (t j))

/-- An extra condition with real content. Equal readings must classify
orbits of ordered pairs, including the converse direction. -/
def PairComplete (L : Law X) (K : Kernel X) :=
  ∀ x y z w, K x y = K z w ↔ ∃ g, Perm g ∧ L g ∧ g x = z ∧ g y = w

/-- A nontrivial, reversible transport generated intrinsically in each
example. The event must commute with every symmetry of the presentation.
The exact numerical table is read again after transporting both arguments. -/
structure FullDatum (L : Law X) (K : Kernel X) (Q : X → X → Prop) (j : X → X) : Prop where
  nonzero : ∃ x y, K x y ≠ 0
  incidence : ∀ x y, Q x y ↔ K x y = 0
  exact : ∀ g, Perm g → (L g ↔ Preserves K g)
  twice : ∀ x, j (j x) = x
  moves : ∃ x, j x ≠ x
  returns : Preserves K j
  natural : ∀ g, Perm g → L g → ∀ x, j (g x) = g (j x)

variable {L : Law X} {K : Kernel X} {Q : X → X → Prop} {j g : X → X}

namespace FullDatum
variable (d : FullDatum L K Q j)
include d

/-- The invariant expansion has precisely the symmetry of the kernel.
Conversely we can recover each kernel fiber among the binary tests. -/
theorem complete (p : Perm g) : AllRelations L g ↔ Preserves K g := by
  constructor
  · intro h x y
    let R : (Bool → X) → Prop := fun t => K (t false) (t true) = K x y
    have inv : Invariant L R := by
      intro u pu lu t
      unfold R
      rw [(d.exact u pu).mp lu]
    exact (h Bool R inv (fun b => if b then y else x)).mp rfl
  · intro h _ _ r
    exact r g p ((d.exact g p).mpr h)

theorem all : AllRelations L j :=
  (d.complete (perm_of_twice d.twice)).mpr d.returns

theorem edge (x y : X) : Q x y ↔ Q (j x) (j y) := by
  exact (d.incidence _ _).trans
    ((iff_of_eq (congrArg (fun n => n = 0) (d.returns x y).symm)).trans
      (d.incidence _ _).symm)

/-- Includes relations involving a distinguished current point as well
as the other arguments. Carry the point and the arguments together. -/
theorem pointed {I : Type} (R : X → (I → X) → Prop)
    (h : ∀ u, Perm u → L u → ∀ s t, R s t ↔ R (u s) (fun i => u (t i)))
    (s : X) (t : I → X) : R s t ↔ R (j s) (fun i => j (t i)) :=
  h j (perm_of_twice d.twice) ((d.exact j (perm_of_twice d.twice)).mpr d.returns) s t

/-- The action only reads the moved table, for every pair of arguments.
For each current point the previous point is its next point. -/
def event (k : Kernel X) (turn : X → X) (s : X) : Kernel X × X :=
  (fun u v => k (turn u) (turn v), turn s)

theorem history (s : X) :
    event K j (j s) = (K,s) ∧ event K j s = (K,j s) := by
  have eq : (fun u v => K (j u) (j v)) = K :=
    funext fun u => funext fun v => d.returns u v
  unfold event
  rw [eq,d.twice]
  exact ⟨rfl,rfl⟩

end FullDatum

/-- For a binary fact invariant under the full group, a single scalar
entry decides its truth up to logical equivalence. No choice of representatives. -/
theorem binary_factors (h : PairComplete L K) (B : X → X → Prop)
    (inv : ∀ u, Perm u → L u → ∀ x y, B x y ↔ B (u x) (u y)) :
    ∃ test : Rat → Prop, ∀ x y, B x y ↔ test (K x y) := by
  refine ⟨fun n => ∃ z w, K z w = n ∧ B z w,fun x y =>
    ⟨fun b => ⟨x,y,rfl,b⟩,?_⟩⟩
  rintro ⟨z,w,eq,b⟩
  obtain ⟨u,p,l,rfl,rfl⟩ := (h z w x y).mp eq
  exact (inv u p l z w).mp b

#print axioms FullDatum.complete
#print axioms FullDatum.all
#print axioms FullDatum.edge
#print axioms FullDatum.pointed
#print axioms FullDatum.history
#print axioms binary_factors

/-- Equality of the entire matrix has one simultaneous witness, even on
tuples with repeated points. I can be empty, finite, or infinite. -/
def CompleteTuples (L : Law X) (K : Kernel X) :=
  ∀ (I : Type) (x y : I → X), (∀ i j, K (x i) (x j) = K (y i) (y j)) ↔
    ∃ g, Perm g ∧ L g ∧ ∀ i, g (x i) = y i

theorem arbitrary_arity (h : CompleteTuples L K) {I : Type} (R : (I → X) → Prop) :
    Invariant L R ↔ ∃ test : (I → I → Rat) → Prop,
      ∀ x, R x ↔ test (fun i j => K (x i) (x j)) := by
  constructor
  · intro inv
    refine ⟨fun m => ∃ y, (∀ i j, K (y i) (y j) = m i j) ∧ R y,
      fun x => ⟨fun r => ⟨x,fun _ _ => rfl,r⟩,?_⟩⟩
    rintro ⟨y,eq,r⟩
    obtain ⟨g,p,l,m⟩ := (h I y x).mp eq
    have same : (fun i => g (y i)) = x := funext m
    exact same ▸ (inv g p l y).mp r
  · rintro ⟨test,t⟩ g p l x
    let y := fun i => g (x i)
    have same : (fun i j => K (x i) (x j)) = (fun i j => K (y i) (y j)) :=
      funext fun i => funext fun j => (h I x y).mpr ⟨g,p,l,fun _ => rfl⟩ i j
    exact (t x).trans ((iff_of_eq (congrArg test same)).trans (t y).symm)

#print axioms arbitrary_arity
end Concise.NativeIncidenceDiagram.SymmetryTest
