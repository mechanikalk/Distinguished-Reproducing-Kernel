import ReturnGeneratedComparison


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


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
open Concise.FieldModel.Ordered

variable {α β γ : series.Limit}

/-- Computation of the signed comparison on the common line.
    The tower inverse takes zero to zero. -/
def ge_label (sign : Bool) (α β : series.Limit) : series.Limit :=
  match sign with
  | true =>
    let a := series.add series.one (series.mul α β)
    series.mul (series.mul a a) a
  | false =>
    let a := series.add (series.neg (series.mul α β)) series.one
    series.inv (series.mul (series.mul a a) a)

theorem ge_read_cube (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (l : ge_read Q e f o (series.mul (series.mul α α) α) z) :
    Cube Q e x z := by
  obtain ⟨y,j⟩ := ge_total h s (series.mul α α)
  have p := s.1.spine
  exact ⟨y,(p.incidence.projective_times p.moves _ _ _).mpr (ge_read_times h s i i j),
    (p.incidence.projective_times p.moves _ _ _).mpr (ge_read_times h s j i l)⟩

theorem ge_read_inverse (h : rf_law Q e o) (s : Start Q e f o)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o (series.inv α) y) :
    (Origin Q x ∧ Origin Q y) ∨ Projective.inverse Q e x y := by
  have p := s.1.spine
  cases series.dec α series.zero with
  | isTrue eq =>
    subst α
    rw [series.inv_zero] at j
    have l := ge_read_single h s (ge_read_zero h s) i
    have r := ge_read_single h s (ge_read_zero h s) j
    exact .inl ⟨l ▸ p.origin,r ▸ p.origin⟩
  | isFalse nz =>
    have v := (ge_read_times_iff h s i j (ge_read_one h s)).mpr (series.mul_inv α nz)
    exact .inr ((p.incidence.projective_times p.moves _ _ _).mpr v)

theorem ge_evaluate (h : rf_law Q e o) (s : Start Q e f o) (sign : Bool)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y)
    (l : ge_read Q e f o (ge_label sign α β) z) : Dual Q e sign x y z := by
  have p := s.1.spine
  obtain ⟨a,m⟩ := ge_total h s (series.mul α β)
  have prod := ge_read_times h s i j m
  have adj := cb_real s ((ge_iff h s y).mp ⟨_,j⟩)
  have pair := line_pair p (cb_real s ((ge_iff h s x).mp ⟨_,i⟩)).1 adj prod
  have one := ge_read_one h s
  cases sign with
  | true =>
    dsimp only [ge_label] at l
    obtain ⟨b,u⟩ := ge_total h s (series.add series.one (series.mul α β))
    have v := (p.incidence.projective_plus p.moves _ _ _).mpr (ge_read_plus h s one m u)
    exact ⟨b,⟨a,pair,v⟩,ge_read_cube h s u l⟩
  | false =>
    dsimp only [ge_label] at l
    let r := series.mul α β
    let t := series.add (series.neg r) series.one
    obtain ⟨b,u⟩ := ge_total h s t
    have eq : series.add r t = series.one := by
      unfold t
      rw [← series.add_assoc,series.add_neg,series.add_comm,series.add_zero]
    have v := (p.incidence.projective_plus p.moves _ _ _).mpr
      ((ge_read_plus_iff h s m u one).mpr eq)
    obtain ⟨d,w⟩ := ge_total h s (series.mul (series.mul t t) t)
    exact ⟨b,⟨a,pair,v⟩,d,ge_read_cube h s u w,ge_read_inverse h s w l⟩

theorem ge_value_iff (h : rf_law Q e o) (s : Start Q e f o) (sign : Bool)
    (i : ge_read Q e f o α x) (j : ge_read Q e f o β y) :
    Dual Q e sign x y z ↔ ge_read Q e f o (ge_label sign α β) z := by
  refine ⟨fun hit => ?_,ge_evaluate h s sign i j⟩
  obtain ⟨w,l⟩ := ge_total h s (ge_label sign α β)
  obtain ⟨v,_,_,only⟩ := dual_value s.1.spine s.from_contact (cx_ab s) sign x y
  have eq := (only w (ge_evaluate h s sign i j l)).trans (only z hit).symm
  exact eq ▸ l

#print axioms ge_label
#print axioms ge_read_cube
#print axioms ge_read_inverse
#print axioms ge_evaluate
#print axioms ge_value_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
