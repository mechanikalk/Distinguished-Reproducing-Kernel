import ReturnComplexGrid
import ReturnComplexStep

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

theorem cs_scale_forward (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (pair : Projective.pairing Q e x y z)
    (val : cs_eval Q e f i z α) (read : cs_eval Q e f i d δ) :
    Dual Q e true x y d ↔ cs_step Q e f o α (cs_one Q e f o) δ := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨a,ea⟩ := g.sum_exists p.origin (adjoint_unit p).1 (cs_eval_radial s val)
  have av := cs_eval_add_value s (cs_eval_one s ph) val ea
  apply Iff.trans _ (cs_forward_iff h s nh (cs_eval_state s val)).symm
  apply Iff.trans _ (cs_eval_cube h s nh ph av read)
  refine ⟨?_,fun c => ⟨a,⟨z,pair,(add _ _ _).mpr ea⟩,c⟩⟩
  rintro ⟨b,⟨w,pw,eb⟩,bd⟩
  obtain rfl := pair_unique p pair pw
  obtain rfl := g.single p.origin ea ((add _ _ _).mp eb)
  exact bd

theorem cs_eval_cube_value (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (val : cs_eval Q e f i a α) (cu : Cube Q e a b) :
    cs_eval Q e f i b (cs_cube Q e f o α) := by
  have mul := s.1.spine.incidence.projective_times s.1.spine.moves
  obtain ⟨k,aa,ak⟩ := cu
  exact cs_eval_mul_value h s nh ph
    (cs_eval_mul_value h s nh ph val val ((mul _ _ _).mp aa)) val ((mul _ _ _).mp ak)

theorem cs_eval_gap (s : Start Q e f o) (ph : AxialPhase Q e f o i) (val : cs_eval Q e f i z α) (za : Plus Q e f z a e) :
    cs_eval Q e f i a (cs_add Q e f (cs_one Q e f o) (cs_neg Q e f o α)) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have re := (adjoint_unit p).1
  obtain ⟨r,zr⟩ := g.solve p.origin (cs_eval_radial s val) (adjoint_zero p).1
  obtain ⟨t,rt⟩ := g.sum_exists p.origin ((add _ _ _).mpr zr).2.1 re
  have zt := add_chain p zr rt (g.commute p.origin (g.plus_zero re p.origin))
  obtain rfl := g.cancel p.origin za zt
  exact cs_eval_add_value s (cs_eval_one s ph) (cs_eval_neg_value s ph val zr)
    (g.commute p.origin rt)

theorem cs_scale_reverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (pair : Projective.pairing Q e x y z)
    (val : cs_eval Q e f i z α) (read : cs_eval Q e f i d δ) (inside : UnitInterior Q z) :
    Dual Q e false x y d ↔ cs_step Q e f o (cs_neg Q e f o α) δ (cs_one Q e f o) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨a,za⟩ := g.solve p.origin (cs_eval_radial s val) (adjoint_unit p).1
  have av := cs_eval_gap s ph val za
  constructor
  · rintro ⟨t,⟨w,pw,wt⟩,cell⟩
    obtain rfl := pair_unique p pair pw
    have eq := g.cancel p.origin za ((add z t e).mp wt)
    subst t
    change ∃ b, Cube Q e a b ∧ ((Origin Q b ∧ Origin Q d) ∨ Projective.inverse Q e b d) at cell
    obtain ⟨b,ab,inv⟩ := cell
    have live := bs_nonpole s inside za
    exact (cs_eval_inverse h s nh ph (cs_eval_cube_value h s nh ph av ab) read).mp
      (inv.resolve_left (fun u => live ((compact_cube_zero p ab).mp u.1)))
  intro j
  obtain ⟨b,ab⟩ := bs_cube p (cs_eval_radial s av)
  exact ⟨a,⟨z,pair,(add _ _ _).mpr za⟩,b,ab,
    .inr ((cs_eval_inverse h s nh ph (cs_eval_cube_value h s nh ph av ab) read).mpr j)⟩

/-- Both observed tables evaluate the same relation with one scale
    pinned at the same unit. The reverse reading uses the open ball. -/
theorem cs_chart_read (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (obs : rf_observe Q e K L)
    (tx : cs_grid Q e f i x α β) (ty : cs_grid Q e f i y γ δ) (dv : cs_eval Q e f i d ζ) :
    (K x y d ↔ cs_step Q e f o (cs_pair Q e f o α β γ δ) (cs_one Q e f o) ζ) ∧
    (UnitInterior Q x → UnitInterior Q y →
      (L x y d ↔ cs_step Q e f o (cs_neg Q e f o (cs_pair Q e f o α β γ δ)) ζ (cs_one Q e f o))) := by
  obtain ⟨k,l⟩ := (rf_seen (rf_forward h).1).mp obs
  obtain ⟨z,_,pair,_⟩ := pair_value s.1.spine x y
  have val := cs_grid_pair h s nh ph tx ty pair
  exact ⟨(k x y d).trans (cs_scale_forward h s nh ph pair val dv),
    fun ix iy => (l x y d).trans
      (cs_scale_reverse h s nh ph pair val dv (bs_cauchy_inner s ix iy pair))⟩

#print axioms cs_scale_forward
#print axioms cs_eval_cube_value
#print axioms cs_eval_gap
#print axioms cs_scale_reverse
#print axioms cs_chart_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
