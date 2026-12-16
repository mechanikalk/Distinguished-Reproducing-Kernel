import ReturnEntryOne
import ReturnEntrySparse

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Equality of entries as determined by all forward paired probes. -/
def ent_same (Q : X → X → Prop) (x y u v : X) :=
  ∀ H J, pmv_pair Q H J → (Chain H Q x y ↔ Chain H Q u v)

theorem ent_equiv :
    (∀ x y, ent_same Q x y x y) ∧
    (∀ x y u v, ent_same Q x y u v → ent_same Q u v x y) ∧
    (∀ x y u v i j, ent_same Q x y u v → ent_same Q u v i j → ent_same Q x y i j) :=
  ⟨fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ h _ _ p => (h _ _ p).symm,
    fun _ _ _ _ _ _ h k _ _ p => (h _ _ p).trans (k _ _ p)⟩

theorem ent_forget (h : ent_same Q x y u v) : Q x y ↔ Q u v :=
  ent_identity.symm.trans ((h _ _ (pmv_of (sc_refl Q))).trans ent_identity)

/-- A further test on a moved row amounts to a single composite
probe on the original row. -/
theorem ent_move (base : cpx_base Q e o M) (p : pmv_pair Q P T)
    (xa : P x a) (ub : P u b) (h : ent_same Q x y u v) : ent_same Q a y b v := by
  intro H J m
  have g := (cpx_pairs base).1
  have pair := pmv_join p m
  obtain ⟨i,ai⟩ := m.1.1 a
  obtain ⟨j,bj⟩ := m.1.1 b
  have read {x a i y : X} (xa : P x a) (ai : H a i) :
      Chain (Chain P H) Q x y ↔ Chain H Q a y :=
    (ent_row (g _ _ pair) ⟨a,xa,ai⟩).trans (ent_row (g _ _ m) ai).symm
  exact (read xa ai).symm.trans ((h _ _ pair).trans (read ub bj))

/-- Equality of readings is independent of which side faces the
observer. Transposing both cells reverses the partner action. -/
theorem ent_flip (base : cpx_base Q e o M) (h : ent_same Q x y u v) :
    ent_same Q y x v u := by
  intro H J m
  have p := (cpx_pairs base).1 _ _ m
  have back := rb_shift_back (sc_swap base.1 p)
  have read (x y : X) : Chain H Q y x ↔ Chain (fun a b => J b a) Q x y := by
    obtain ⟨a,ya⟩ := p.1.1 y
    obtain ⟨b,bx⟩ := p.2.1.2.1 x
    have eq : Q y b ↔ Q b y := ⟨base.1 _ _,base.1 _ _⟩
    exact (ent_row p ya).trans ((p.2.2 ya bx).symm.trans
      (eq.trans (ent_row back (x:=x) (a:=b) bx).symm))
  exact (read x y).trans ((h _ _ (pmv_of back)).trans (read u v).symm)

/-- The coarsest comparison that respects the incidence bit and reuse
of the same row instruction. This is a universal property on the
original labels, including labels with duplicate rows. -/
theorem ent_coarsest {W : X → X → X → X → Prop}
    (bit : ∀ x y u v, W x y u v → (Q x y ↔ Q u v))
    (carry : ∀ H J, pmv_pair Q H J → ∀ x y u v i j,
      W x y u v → H x i → H u j → W i y j v)
    (h : W x y u v) : ent_same Q x y u v := by
  intro H J p
  constructor
  · rintro ⟨i,xi,iy⟩
    obtain ⟨j,uj⟩ := p.1.1 u
    exact ⟨j,uj,(bit _ _ _ _ (carry H J p _ _ _ _ _ _ h xi uj)).mp iy⟩
  rintro ⟨j,uj,jv⟩
  obtain ⟨i,xi⟩ := p.1.1 x
  exact ⟨i,xi,(bit _ _ _ _ (carry H J p _ _ _ _ _ _ h xi uj)).mpr jv⟩

theorem ent_column (base : cpx_base Q e o M) (p : pmv_pair Q P T)
    (ya : P y a) (vb : P v b) (h : ent_same Q x y u v) : ent_same Q x a u b :=
  ent_flip base (ent_move base p ya vb (ent_flip base h))

theorem ent_complete (ok : pmx_datum Q) (p : pmv_pair Q P T)
    (xu : P x u) (yv : T y v) : ent_same Q x y u v :=
  fun _ _ m => ent_every ok p m xu yv

#print axioms ent_same
#print axioms ent_equiv
#print axioms ent_forget
#print axioms ent_move
#print axioms ent_flip
#print axioms ent_coarsest
#print axioms ent_column
#print axioms ent_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
