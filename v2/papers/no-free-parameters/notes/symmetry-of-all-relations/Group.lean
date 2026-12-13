import Event

/-!
Read the symmetry literally as the full group of the presented relations.
This version of the event returns a group action on the sites. The zero
pattern also has a description in the group action alone, without a scalar
threshold, a reference pair or an externally named orbit.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest

/-- Quantifying over all subsets, including arbitrarily named individual
sites, instead of structural relationships would freeze every site. -/
theorem all_unary_fixes {X : Type} {u : X → X}
    (every : ∀ R : X → Prop, ∀ x, R x ↔ R (u x)) : u = id :=
  funext fun x => (every (fun y => y = x) x).mp rfl

def sameOrbit {X : Type} (G : Law X) (x y u v : X) :=
  ∃ g, G g ∧ g x = u ∧ g y = v

/-- Compare distinct sites when their ordered pair belongs to an orbit
that forms a triangle of the same kind of ordered pair. -/
def triangle {X : Type} (G : Law X) (x y : X) :=
  x ≠ y ∧ ∃ z, sameOrbit G x y y z ∧ sameOrbit G x y z x

namespace Six
open Col

def presented (s : State) (g : Pt → Pt) :=
  ∀ x y, side (s (g x)) (s (g y)) = side (s x) (s y) ∧
         column (s (g x)) (s (g y)) = column (s x) (s y)

def symmetry (s : State) (g : Pt → Pt) := Perm g ∧ AllRelations (presented s) g

theorem group_eq {s : State} (h : admitted s) (g : Pt → Pt) :
    symmetry s g ↔ Perm g ∧ law g := by
  have hp : presented s = law := by
    funext u
    unfold presented law
    simp only [(h.2 _ _).1,(h.2 _ _).2]
  unfold symmetry
  rw [hp]
  exact ⟨fun ⟨p,r⟩ => ⟨p,(exact_law g).mpr ((datum.complete p).mp r)⟩,
    fun ⟨p,r⟩ => ⟨p,(datum.complete p).mpr ((exact_law g).mp r)⟩⟩

theorem orbit_eq {s : State} (h : admitted s) (x y u v : Pt) :
    sameOrbit (symmetry s) x y u v ↔ K x y = K u v := by
  rw [pair_complete]
  unfold sameOrbit
  simp only [group_eq h,and_assoc]

private theorem common_side (x y z : Bool)
    (a : decide (x=y) = decide (y=z)) (b : decide (x=y) = decide (z=x)) : x=y := by
  cases x <;> cases y <;> cases z <;> first | rfl | contradiction

private theorem witness (i j : Col) : ∃ k, j ≠ k ∧ k ≠ i := by
  cases i <;> cases j <;> first | exact ⟨a,by decide⟩ | exact ⟨b,by decide⟩ | exact ⟨c,by decide⟩

theorem incidence_from_group {s : State} (h : admitted s) :
    triangle (symmetry s) = Q := by
  funext x y
  apply propext
  constructor
  · rintro ⟨ne,z,p,q⟩
    have same := common_side x.1 y.1 z.1
      (decode ((orbit_eq h _ _ _ _).mp p)).1 (decode ((orbit_eq h _ _ _ _).mp q)).1
    exact ⟨same,fun eq => ne (Prod.ext same eq)⟩
  · intro edge
    obtain ⟨k,yk,kx⟩ := witness x.2 y.2
    have a := (reads x y).mp edge
    have b := (reads y (x.1,k)).mp ⟨edge.1.symm,yk⟩
    have c := (reads (x.1,k) x).mp ⟨rfl,kx⟩
    exact ⟨fun eq => edge.2 (congrArg Prod.snd eq),_,
      (orbit_eq h _ _ _ _).mpr (a.trans b.symm),(orbit_eq h _ _ _ _).mpr (a.trans c.symm)⟩

/-- The group, acting on the sites, characterizes the actual motion. -/
theorem motion_from_group {s : State} (h : admitted s) (u : Pt → Pt)
    (comm : ∀ g, symmetry s g → ∀ x, u (g x) = g (u x)) (moves : ∃ x, u x ≠ x) :
    advance s = fun x => u (s x) :=
  funext fun x => (movement h x).trans
    (central_unique u (fun g p l => comm g ((group_eq h g).mpr ⟨p,l⟩)) moves (s x)).symm

def groupEvent (s : State) := (symmetry (advance s), advance s)

/-- The first output is computed on the new presentation. The group is
nontrivial and returns exactly, in both directions. The group-defined
incidence has a fork and no rectangle, yet fails for *every* marking. -/
theorem group_obstruction {s : State} (h : admitted s) :
    let G := symmetry s
    G turn ∧ turn ≠ id ∧ admitted (advance s) ∧ advance s ≠ s ∧
    groupEvent s = (G,advance s) ∧ groupEvent (advance s) = (G,s) ∧
    Fork (triangle G) ∧ ¬ Box (triangle G) ∧
    ∀ e f i, ¬ LocalBook.Pressure (triangle G) e f i := by
  have eq : symmetry (advance s) = symmetry s := funext fun g =>
    propext ((group_eq (closed h) g).trans (group_eq h g).symm)
  refine ⟨(group_eq h _).mpr ⟨perm_of_twice turn_twice,turn_law⟩,
    fun p => free (false,a) (congrFun p _),closed h,changes h,?_,?_,?_⟩
  · unfold groupEvent
    rw [eq]
  · unfold groupEvent
    rw [back h]
  · rw [incidence_from_group h]
    exact ⟨fork,no_box,no_pressure⟩

#print axioms all_unary_fixes
#print axioms group_eq
#print axioms orbit_eq
#print axioms incidence_from_group
#print axioms motion_from_group
#print axioms group_obstruction
end Six
end Concise.NativeIncidenceDiagram.SymmetryTest
