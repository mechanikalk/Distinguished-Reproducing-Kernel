import OrderedGeometryPole
import OrderedPhase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {C : polar_code_carrier Q e} {A : polar_code_carrier (Links K) e} {D : X → X → Prop}

/-- A skew code gives a phase exactly when its first image retains
    the original negative pole. The square equation is derived here. -/
theorem ordered_geometry_phase_iff (r : ReturnsAt K e f o) (A : Rc) :
    let p := r.spine
    ordered_phase p A ↔ eqc (polar_code_star p A) (polar_code_neg p A) ∧
      ∃ u, ordered_geometry_action p A e u ∧ Dual (Links K) e false u u o := by
  intro p
  obtain ⟨i,ri,ai,_⟩ := A.property
  obtain ⟨j,_,nj,_⟩ := (polar_code_neg p A).property
  have read := (ordered_phase_read r ai nj).trans (Cycle.output_iff r)
  constructor
  · intro ph
    obtain ⟨ij,mul,_⟩ := read.mp ph
    exact ⟨ph.1,i,(ordered_geometry_mark p A i).mpr ai,
      (SignedFrame.signed_zero_unit p).mpr (line_pair p ri ij mul)⟩
  rintro ⟨sk,u,eu,pole⟩
  obtain rfl := polar_code_unique ((ordered_geometry_mark p A u).mp eu) ai
  have ij := (polar_code_star_read p ai).mp ((polar_code_ext.mp sk j).mpr nj)
  obtain ⟨_,mul⟩ := p.product ri ij.1
  have unit := pair_unique p (line_pair p ri ij mul) ((SignedFrame.signed_zero_unit p).mp pole)
  exact read.mpr ⟨ij,unit ▸ mul,(polar_code_neg_read p ai).mp nj⟩

theorem ordered_geometry_phase_motion (r : ReturnsAt K e f o) (ph : ordered_phase r.spine A) :
    Transport K (ordered_geometry_action r.spine A) :=
  (ordered_geometry_calibration r A).2.1.mpr ((ordered_geometry_phase_iff r A).mp ph).2

/-- The quarter-turn from a code commutes with every exact table
    transport. Its two-step and four-step graphs are exact on rows. -/
theorem ordered_geometry_phase_turn (r : ReturnsAt K e f o) (ph : ordered_phase r.spine A) :
    let Q := Links K
    let T := ordered_geometry_action r.spine A
    CentralMotion K T ∧ SquaresTo K T (HalfTurn Q) ∧
    (∀ x z, (∃ y, T x y ∧ T y z) ↔ IntrinsicSum Q x z o) ∧
    (∀ x z, (∃ u y v, T x u ∧ T u y ∧ T y v ∧ T v z) ↔ SameRow Q x z) ∧
    (∀ x y u v a b, T x u → T y v → Projective.pairing Q e u y a →
      Projective.pairing Q e x v b → Plus Q e f a b o) ∧
    ∀ x y u v a b, T x u → T y v → IntrinsicSum Q a b o →
      (Area Q e f x y a ↔ Area Q e f u v b) := by
  intro Q T
  have p := r.spine
  obtain ⟨i,_,ai,_⟩ := A.property
  obtain ⟨j,_,nj,_⟩ := (polar_code_neg p A).property
  have output := (ordered_phase_read r ai nj).mp ph
  have phase := (Cycle.phase_iff r).mp ⟨j,output⟩
  obtain ⟨ij,mul,neg⟩ := (Cycle.output_iff r).mp output
  have sc := ordered_geometry_scale p ai
  have central := rows_turn_scale_central r (ordered_geometry_phase_motion r ph)
    (fun x u => (sc x u).mp)
  have two (x z : X) : (∃ y, T x y ∧ T y z) ↔ IntrinsicSum Q x z o :=
    (exists_congr fun y => and_congr (sc x y) (sc y z)).trans (Cycle.twice_iff r ij mul neg)
  refine ⟨central,?_,two,?_,?_,?_⟩
  · intro x y z w xy yz xw
    exact (halfturn_bridge p).same_row
      ((half_iff p x z).mpr ((two x z).mp ⟨y,xy,yz⟩)) xw
  · intro x z
    exact (exists_congr fun u => exists_congr fun y => exists_congr fun v =>
      and_congr (sc x u) (and_congr (sc u y) (and_congr (sc y v) (sc v z)))).trans
        (Cycle.four_iff r ij mul neg)
  · exact fun x y u v _ _ xu yv => Cycle.phase_skew r phase ((sc x u).mp xu) ((sc y v).mp yv)
  exact fun x y u v _ _ xu yv => rows_turn_phase_area r phase ((sc x u).mp xu) ((sc y v).mp yv)

#print axioms ordered_geometry_phase_iff
#print axioms ordered_geometry_phase_motion
#print axioms ordered_geometry_phase_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
