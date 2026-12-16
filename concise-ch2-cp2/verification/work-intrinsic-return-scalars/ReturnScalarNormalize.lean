import ReturnScalarHua
import ReturnScalarPhase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

/-- The map has to carry the inverse pairs, but it need not match the units. -/
def cx_unmarked (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  (∀ {x y}, T x y → Adjoint Q e f x x ∧ Adjoint R E F y y) ∧
  (∀ x, Adjoint Q e f x x → ∃ y, T x y) ∧
  (∀ y, Adjoint R E F y y → ∃ x, T x y) ∧
  ir_carry T (Plus Q e f) (Plus R E F) ∧
  ∀ {x y a b}, T x a → T y b → (Times Q e f x y e ↔ Times R E F a b E)

def cx_negative (R : Y → Y → Prop) (E F O : Y) (T : X → Y → Prop) (x : X) (y : Y) :=
  ∃ v, T x v ∧ Plus R E F v y O

theorem cx_unmark (m : cx_inverse Q e f R E F T) : cx_unmarked Q e f R E F T :=
  ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.2⟩

theorem cx_negative_fixed (p : Spine Q e f o) (ax : Adjoint Q e f x x)
    (xy : Plus Q e f x y o) : Adjoint Q e f y y := by
  have g := Seed.moves p.incidence p.moves
  obtain ⟨v,yv⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr xy).2.1
  obtain ⟨w,xv⟩ := g.sum_exists p.origin ax.1 yv.1
  have wo := adjoint_unique p (ax.add p yv xy xv) (adjoint_zero p)
  have vy := g.cancel p.origin (wo ▸ xv : Plus Q e f x v o) xy
  exact vy ▸ yv

theorem cx_negative_add (p : Spine Q e f o)
    (xi : Plus Q e f x i o) (yj : Plus Q e f y j o) (zk : Plus Q e f z k o)
    (xy : Plus Q e f x y z) : Plus Q e f i j k := by
  have g := Seed.moves p.incidence p.moves
  have ri := ((p.incidence.projective_plus p.moves _ _ _).mpr xi).2.1
  have rj := ((p.incidence.projective_plus p.moves _ _ _).mpr yj).2.1
  obtain ⟨a,ij⟩ := g.sum_exists p.origin ri rj
  have za := p.plus_medial xy ij xi yj (g.plus_zero (zero_axis p.origin) p.origin)
  exact g.cancel p.origin za zk ▸ ij

theorem cx_negative_mul (p : Spine Q e f o) (xi : Plus Q e f x i o)
    (yj : Plus Q e f y j o) (xy : Times Q e f x y z) : Times Q e f i j z := by
  have ri := ((p.incidence.projective_plus p.moves _ _ _).mpr xi).2.1
  have rj := ((p.incidence.projective_plus p.moves _ _ _).mpr yj).2.1
  obtain ⟨a,ij⟩ := p.product ri rj
  exact (opposite_factors p xi yj xy ij).symm ▸ ij

theorem cx_negative_map (q : Spine R E F O) (m : cx_unmarked Q e f R E F T) :
    cx_unmarked Q e f R E F (cx_negative R E F O T) := by
  have g := Seed.moves q.incidence q.moves
  have neg : ∀ {i j}, Plus R E F i j O → Plus R E F j i O := fun h => g.commute q.origin h
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ _ ⟨_,h,k⟩
    exact ⟨(m.1 h).1,cx_negative_fixed q (m.1 h).2 k⟩
  · intro x ax
    obtain ⟨i,xi⟩ := m.2.1 x ax
    obtain ⟨j,ij⟩ := g.solve q.origin (m.1 xi).2.1 (zero_axis q.origin)
    exact ⟨j,i,xi,ij⟩
  · intro j aj
    obtain ⟨i,ji⟩ := g.solve q.origin aj.1 (zero_axis q.origin)
    obtain ⟨x,xi⟩ := m.2.2.1 i (cx_negative_fixed q aj ji)
    exact ⟨x,i,xi,neg ji⟩
  · rintro _ _ _ _ _ _ ⟨_,x,i⟩ ⟨_,y,j⟩ ⟨_,z,k⟩
    exact (m.2.2.2.1 x y z).trans ⟨cx_negative_add q i j k,
      cx_negative_add q (neg i) (neg j) (neg k)⟩
  rintro _ _ _ _ ⟨_,x,i⟩ ⟨_,y,j⟩
  exact (m.2.2.2.2 x y).trans ⟨cx_negative_mul q i j,cx_negative_mul q (neg i) (neg j)⟩

/-- The image of the unit squares to the unit. A single global change of
    sign suffices whenever this image is the opposite unit. -/
theorem cx_normalize_sign (s : Start Q e f o) (t : Start R E F O)
    (m : cx_unmarked Q e f R E F T) :
    cx_fixed Q e f R E F T ∨ cx_fixed Q e f R E F (cx_negative R E F O T) := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨i,ei⟩ := m.2.1 e (adjoint_unit p)
  have sq := (m.2.2.2.2 ei ei).mp (p.unit_left (.inl rfl))
  rcases (ordered_heat_square_sign q (cx_ab t) sq (q.unit_left (.inl rfl))).mp rfl with h|h
  · exact .inl (cx_hua s t ⟨m.1,m.2.1,m.2.2.1,h ▸ ei,m.2.2.2⟩)
  have n := cx_negative_map q m
  exact .inr (cx_hua s t ⟨n.1,n.2.1,n.2.2.1,⟨i,ei,h⟩,n.2.2.2⟩)

theorem cx_normalize (s : Start Q e f o) (t : Start R E F O)
    (m : cx_unmarked Q e f R E F T) : ∃ W, cx_fixed Q e f R E F W :=
  (cx_normalize_sign s t m).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

#print axioms cx_unmarked
#print axioms cx_negative
#print axioms cx_unmark
#print axioms cx_negative_fixed
#print axioms cx_negative_add
#print axioms cx_negative_mul
#print axioms cx_negative_map
#print axioms cx_normalize_sign
#print axioms cx_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
