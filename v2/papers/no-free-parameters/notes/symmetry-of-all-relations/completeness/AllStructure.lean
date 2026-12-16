import SymAction

/-!
A state presents its relations on one carrier. Symmetries are the native
two-sided correspondences, with all slots (including the output) moving.
No condition on limits occurs here.
-/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Concise.FieldModel.SymmetryReview
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

abbrev Table (X : Type) := X → X → X → Prop
abbrev Moves (X : Type) := (X → X → Prop) → Prop

variable {X I : Type} {K L : Table X} {D : X → X → Prop} {A : Moves X}
variable {e f o : X}

def Sym (K : Table X) : Moves X := fun D => Corresponds D K K

/-- References that occur among the arguments travel along with the points. -/
def Respects (D : X → X → Prop) (P : (I → X) → Prop) :=
  ∀ u v : I → X, (∀ i, D (u i) (v i)) → (P u ↔ P v)

def Structural (A : Moves X) (P : (I → X) → Prop) :=
  ∀ D, A D → Respects D P

/-- Compute the symmetry of the entire family at once, at arbitrary arity. -/
def Recover (A : Moves X) : Moves X :=
  fun D => Covers D ∧ ∀ (I : Type) (P : (I → X) → Prop), Structural A P → Respects D P

def SameSym (K L : Table X) := ∀ D, Sym K D ↔ Sym L D

def SameRelations (K L : Table X) :=
  ∀ (I : Type) (P : (I → X) → Prop), Structural (Sym K) P ↔ Structural (Sym L) P

inductive Slot where | left | right | result

def triple (x y z : X) : Slot → X
  | .left => x
  | .right => y
  | .result => z

def entry (K : Table X) (v : Slot → X) := K (v .left) (v .right) (v .result)

theorem graph_structural (K : Table X) : Structural (Sym K) (entry K) := by
  intro D d u v pairs
  exact d.2 (pairs .left) (pairs .right) (pairs .result)

/-- The comparison graph witnesses the reverse inclusion. -/
theorem recover_sym (K : Table X) (D : X → X → Prop) : Recover (Sym K) D ↔ Sym K D := by
  constructor
  · rintro ⟨cov,all⟩
    refine ⟨cov,?_⟩
    intro x y z a b c xa yb zc
    apply all Slot (entry K) (graph_structural K) (triple x y z) (triple a b c)
    intro i
    cases i
    · exact xa
    · exact yb
    · exact zc
  · intro g
    exact ⟨g.1,fun _ _ h => h D g⟩

theorem all_iff : SameRelations K L ↔ SameSym K L := by
  constructor
  · intro h D
    constructor
    · intro g
      exact (recover_sym L D).mp ⟨g.1,fun I P t => ((h I P).mpr t) D g⟩
    · intro g
      exact (recover_sym K D).mp ⟨g.1,fun I P t => ((h I P).mp t) D g⟩
  · intro h I P
    exact ⟨fun k D d => k D ((h D).mpr d),fun l D d => l D ((h D).mp d)⟩

theorem agree_sym (a : Agree K L) : SameSym K L := by
  intro D
  constructor
  · intro g
    exact ⟨g.1,fun {x y z u v w} h i j =>
      (a x y z).symm.trans ((g.2 h i j).trans (a u v w))⟩
  · intro g
    exact ⟨g.1,fun {x y z u v w} h i j =>
      (a x y z).trans ((g.2 h i j).trans (a u v w).symm)⟩

/-- Pointwise equal tables, full symmetry agreement in both directions,
all invariant relations, and the symmetry recovered from those relations. -/
structure Exact (K L : Table X) : Prop where
  back : Agree K L
  symmetry : SameSym K L
  allRelations : SameRelations K L
  recomputed : ∀ D, Recover (Sym L) D ↔ Sym K D

theorem exact_of_agree (a : Agree K L) : Exact K L := by
  have s := agree_sym a
  exact ⟨a,s,all_iff.mpr s,fun D => (recover_sym L D).trans (s D).symm⟩

/-- The orbit computation also recovers the symmetry of binary incidence
with marked unit. This uses a separate, smaller presentation. -/
theorem joint_exact (r : ReturnsAt K e f o) :
    Exact K (JointRead K e f o) ∧
    (∀ D, Recover (Sym (JointRead K e f o)) D ↔ Bridge (Links K) (Links K) D ∧ D e e) := by
  have g := exact_of_agree r.read
  exact ⟨g,fun D => (g.recomputed D).trans (SymmetryTest.graph_iff r)⟩

theorem acts {j : X → X} (inv : ∀ x, j (j x) = x)
    (g : ∀ x y z, K x y z ↔ K (j x) (j y) (j z)) :
    Sym K (fun x y => j x = y) := by
  refine ⟨⟨fun x => ⟨_,rfl⟩,fun x => ⟨_,inv x⟩⟩,?_⟩
  rintro x y z _ _ _ rfl rfl rfl
  exact g x y z

#print axioms graph_structural
#print axioms recover_sym
#print axioms all_iff
#print axioms agree_sym
#print axioms exact_of_agree
#print axioms joint_exact
#print axioms acts
end Concise.FieldModel.SymmetryReview
