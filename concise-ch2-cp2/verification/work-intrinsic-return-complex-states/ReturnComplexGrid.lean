import ReturnComplexEvalGraph
import ReturnComplexPlane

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- Coordinates of any original point in the plane of comparison states. -/
def cs_grid (Q : X → X → Prop) (e f i x : X) (α β : (X → Prop) × (X → Prop)) :=
  ∃ a b, Grid Q e f a b x ∧ cs_eval Q e f i a α ∧ cs_eval Q e f i b β

theorem cs_grid_total (s : Start Q e f o) (ph : AxialPhase Q e f o i) (x : X) :
    ∃ α β, cs_grid Q e f i x α β := by
  obtain ⟨a,b,g⟩ := s.1.spine.cover x
  obtain ⟨α,u⟩ := cs_eval_total s ph g.1
  obtain ⟨β,v⟩ := cs_eval_total s ph g.2.1
  exact ⟨α,β,a,b,g,u,v⟩

theorem cs_grid_states (s : Start Q e f o) (tx : cs_grid Q e f i x α β) :
    cs_state Q e f α ∧ cs_state Q e f β := by
  obtain ⟨_,_,_,a,b⟩ := tx
  exact ⟨cs_eval_state s a,cs_eval_state s b⟩

theorem cs_grid_pair (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (tx : cs_grid Q e f i x α β) (ty : cs_grid Q e f i y γ δ)
    (xy : Projective.pairing Q e x y z) :
    cs_eval Q e f i z (cs_pair Q e f o α β γ δ) := by
  have p := s.1.spine
  obtain ⟨a,b,u,aa,bb⟩ := tx
  obtain ⟨c,d,v,cc,dd⟩ := ty
  obtain ⟨r,cr⟩ := adjoint_exists p v.1
  obtain ⟨t,dt⟩ := adjoint_exists p v.2.1
  obtain ⟨k,ak⟩ := p.product u.1 cr.1
  obtain ⟨l,bl⟩ := p.product u.2.1 dt.1
  obtain ⟨w,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis ak) (product_axis bl)
  obtain rfl := pair_unique p (pair_grid p u v cr dt ak bl sum) xy
  exact cs_eval_add_value s (cs_eval_mul_value h s nh ph aa (cs_eval_conj_value s ph cc cr) ak)
    (cs_eval_mul_value h s nh ph bb (cs_eval_conj_value s ph dd dt) bl) sum

theorem cs_grid_inside (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (tx : cs_grid Q e f i x α β) :
    UnitInterior Q x ↔ cs_inside Q e f (cs_length Q e f o α β) := by
  have p := s.1.spine
  obtain ⟨u,v⟩ := cs_grid_states s tx
  obtain ⟨z,rz,xx,_⟩ := pair_value p x x
  have fz := norm_square_fixed p (diagonal_square p s.from_contact xx)
  have val := cs_eval_congr (cs_grid_pair h s nh ph tx tx xx) (cs_diagonal h s nh u v)
  have eq := (cs_eval_unique s ph val (cs_eval_real s ph fz)).1
  apply (unit_less p s.from_contact xx).trans
  constructor
  · exact fun ze => ⟨z,⟨fz,fun a b => (eq a).mp b⟩,lub_lt s ze.1 ze.2⟩
  rintro ⟨t,ut,te⟩
  have n := norm_strict_right p s.from_contact (ut.2 z ((eq z).mpr (norm_refl p rz))) te
  exact ⟨lub_le s n,n.2⟩

#print axioms cs_grid
#print axioms cs_grid_total
#print axioms cs_grid_states
#print axioms cs_grid_pair
#print axioms cs_grid_inside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
