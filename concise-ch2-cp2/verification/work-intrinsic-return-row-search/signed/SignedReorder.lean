import SignedSymmetryDual
import SignedFixedFace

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
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Transpose the positions at any specified collection of output
    labels. This operation leaves the point names in place. -/
def hs_reorder (B : X → Prop) (K : X → X → X → Prop) (x y z : X) :=
  (B z ∧ K y x z) ∨ (¬ B z ∧ K x y z)

theorem hs_reorder_at (eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z) (h : B z) :
    U x y z ↔ K y x z :=
  (eq x y z).trans ⟨fun p => (p.resolve_right (fun t => t.1 h)).2,fun p => .inl ⟨h,p⟩⟩

theorem hs_reorder_off (eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z) (h : ¬ B z) :
    U x y z ↔ K x y z :=
  (eq x y z).trans ⟨fun p => (p.resolve_left (fun t => h t.1)).2,fun p => .inr ⟨h,p⟩⟩

/-- The tests used to calculate a dual, apart from the actual label
    in the final lookup. The diagonal is included as a further check. -/
def hs_same_tests (K U : X → X → X → Prop) :=
  (∀ x z, ConstantRow K x z ↔ ConstantRow U x z) ∧
  Equivalent (KernelEdges K) (KernelEdges U) ∧ Equivalent (Links K) (Links U) ∧
  (∀ R, TableAction K R ↔ TableAction U R) ∧
  (∀ R, TableSelected K R ↔ TableSelected U R) ∧
  (∀ x y, hs_half K x y ↔ hs_half U x y) ∧
  (∀ H J, hs_guided K H J ↔ hs_guided U H J) ∧
  (∀ x z, K x x z ↔ U x x z)

theorem hs_reorder_actions
    (pick : ∀ z, B z ∨ ¬ B z)
    (eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z)
    (d : Equivalent (KernelEdges K) (KernelEdges U)) (R : X → X → Prop) :
    TableAction K R ↔ TableAction U R := by
  constructor
  · intro g
    refine ⟨g.total,g.onto,fun a b => g.respects ((d.row _ _).mpr a) ((d.row _ _).mpr b),?_⟩
    intro x y u v xu yv z
    rcases pick z with h|h
    · exact (hs_reorder_at eq h).trans ((g.compares yv xu z).trans (hs_reorder_at eq h).symm)
    exact (hs_reorder_off eq h).trans ((g.compares xu yv z).trans (hs_reorder_off eq h).symm)
  intro g
  refine ⟨g.total,g.onto,fun a b => g.respects ((d.row _ _).mp a) ((d.row _ _).mp b),?_⟩
  intro x y u v xu yv z
  rcases pick z with h|h
  · exact (hs_reorder_at eq h).symm.trans ((g.compares yv xu z).trans (hs_reorder_at eq h))
  exact (hs_reorder_off eq h).symm.trans ((g.compares xu yv z).trans (hs_reorder_off eq h))

theorem hs_quarters_across (d : Equivalent (KernelEdges K) (KernelEdges U))
    (act : ∀ R, TableAction K R ↔ TableAction U R) (R : X → X → Prop) :
    TableSelected K R ↔ TableSelected U R := by
  constructor
  · rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
    exact ⟨(act R).mp g,fun T t => c T ((act T).mpr t),
      fun a b i j k p q r s => (d.row k a).mp (four a b i j k p q r s),
      x,y,z,xy,yz,fun eq => ne ((d.row z x).mpr eq)⟩
  rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
  exact ⟨(act R).mpr g,fun T t => c T ((act T).mp t),
    fun a b i j k p q r s => (d.row k a).mpr (four a b i j k p q r s),
    x,y,z,xy,yz,fun eq => ne ((d.row z x).mp eq)⟩

theorem hs_guided_across
    (act : ∀ R, TableAction K R ↔ TableAction U R)
    (half : ∀ x y, hs_half K x y ↔ hs_half U x y)
    (cells : ∀ x y z, hs_half K z z → (K x y z ↔ U x y z)) (H J : X → X → Prop) :
    hs_guided K H J ↔ hs_guided U H J := by
  have line (i x) :
      (hs_half K i i ∨ ∀ T, TableAction K T → T i i → T x x) ↔
      (hs_half U i i ∨ ∀ T, TableAction U T → T i i → T x x) :=
    ⟨fun h => h.imp (half i i).mp (fun p T g => p T ((act T).mpr g)),
      fun h => h.imp (half i i).mpr (fun p T g => p T ((act T).mp g))⟩
  have hit (x y) : (∃ z, hs_half K z z ∧ K x y z) ↔ ∃ z, hs_half U z z ∧ U x y z := by
    constructor
    · rintro ⟨z,h,k⟩
      exact ⟨z,(half z z).mp h,(cells x y z h).mp k⟩
    rintro ⟨z,h,k⟩
    have p := (half z z).mpr h
    exact ⟨z,p,(cells x y z p).mpr k⟩
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,g⟩
    exact ⟨⟨a,b,fun t i => (line i _).symm.trans ((c t i).trans (line i _))⟩,
      ⟨d,e,fun t i => (line i _).symm.trans ((f t i).trans (line i _))⟩,
      fun t u h => (hit _ _).mp (g t u ((hit _ _).mpr h))⟩
  rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,g⟩
  exact ⟨⟨a,b,fun t i => (line i _).trans ((c t i).trans (line i _).symm)⟩,
    ⟨d,e,fun t i => (line i _).trans ((f t i).trans (line i _).symm)⟩,
    fun t u h => (hit _ _).mpr (g t u ((hit _ _).mp h))⟩

theorem hs_reorder_tests
    (pick : ∀ z, B z ∨ ¬ B z)
    (eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z)
    (origin : ∀ x z, K o x z → ¬ B z)
    (marks : ∀ x z, ConstantRow K x z → ¬ B z ∧ ¬ B x)
    (zero : ∀ z, hs_half K z z → ¬ B z) : hs_same_tests K U := by
  have fixed (x z) : ConstantRow K x z ↔ ConstantRow U x z := by
    constructor
    · intro h y
      exact (hs_reorder_off eq (marks x z h).1).mpr (h y)
    intro h
    have off : ¬ B z := fun bz => origin x z ((hs_reorder_at eq bz).mp (h o)) bz
    exact fun y => (hs_reorder_off eq off).mp (h y)
  have d : Equivalent (KernelEdges K) (KernelEdges U) := by
    intro x y
    constructor
    · rintro ⟨z,i,h,k⟩
      exact ⟨z,i,(hs_reorder_off eq (marks z i k).2).mpr h,(fixed z i).mp k⟩
    rintro ⟨z,i,h,k⟩
    have g := (fixed z i).mpr k
    exact ⟨z,i,(hs_reorder_off eq (marks z i g).2).mp h,g⟩
  have links : Equivalent (Links K) (Links U) := fun x y =>
    ⟨fun p => p.imp (d x y).mp (d y x).mp,fun p => p.imp (d x y).mpr (d y x).mpr⟩
  have act := hs_reorder_actions pick eq d
  have turn := hs_quarters_across d act
  have half (x y) : hs_half K x y ↔ hs_half U x y :=
    ⟨fun ⟨R,h,t⟩ => ⟨R,(turn R).mp h,t⟩,fun ⟨R,h,t⟩ => ⟨R,(turn R).mpr h,t⟩⟩
  refine ⟨fixed,d,links,act,turn,half,
    hs_guided_across act half (fun _ _ z h => (hs_reorder_off eq (zero z h)).symm),?_⟩
  intro x z
  rcases pick z with h|h
  · exact (hs_reorder_at eq h).symm
  exact (hs_reorder_off eq h).symm

#print axioms hs_reorder
#print axioms hs_reorder_at
#print axioms hs_reorder_off
#print axioms hs_same_tests
#print axioms hs_reorder_actions
#print axioms hs_quarters_across
#print axioms hs_guided_across
#print axioms hs_reorder_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
