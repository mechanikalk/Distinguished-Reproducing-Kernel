import ReturnHalfTests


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}



/-- Membership in every interval transfers exactly. The endpoints
    need only have representatives along the bridge. -/
theorem hr_common_bridge {B : Y → Y → Prop}
    (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (i : T x x') :
    dy_common Q e (fun l m => ∃ r t, T l r ∧ T m t ∧ B r t) x ↔
      dy_common R E B x' := by
  constructor
  · intro hit r t rt
    obtain ⟨l,k⟩ := d.right r
    obtain ⟨m,j⟩ := d.right t
    obtain ⟨lx,xm⟩ := hit l m ⟨r,t,k,j,rt⟩
    exact ⟨(lub_bridge_norm a b d g k i).mp lx,(lub_bridge_norm a b d g i j).mp xm⟩
  rintro hit l m ⟨r,t,k,j,rt⟩
  obtain ⟨rx,xt⟩ := hit r t rt
  exact ⟨(lub_bridge_norm a b d g k i).mpr rx,(lub_bridge_norm a b d g i j).mpr xt⟩

/-- The common point is radial because it meets the initial interval.
    Thus even a rival of unknown radiality cannot share its preimage. -/
theorem hr_common_equal {B : Y → Y → Prop}
    (b : DistinctAxis R E) (d : Bridge Q R T) (chain : dy_chain R E O B)
    (hit : dy_common R E B x') (i : T x x') (j : T y y') (eq : y=x) : y'=x' := by
  obtain ⟨_,_,_,sum⟩ := (hit O E chain.1).1
  exact b sum.2.2.1 (d.same_row (eq ▸ j : T x y') i)

theorem hr_hit_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (law : hr_hit Q e o) : hr_hit R E O := by
  intro B chain
  obtain ⟨x,hit⟩ := law _ (dy_chain_pull a b d g z chain)
  obtain ⟨u,i⟩ := d.left x
  exact ⟨u,(hr_common_bridge (B:=B) a b d g i).mp hit⟩

theorem hr_single_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (law : hr_single Q e o) :
    hr_single R E O := by
  intro B chain u v hu hv
  obtain ⟨x,i⟩ := d.right u
  obtain ⟨y,j⟩ := d.right v
  exact hr_common_equal b d chain hv j i
    (law _ (dy_chain_pull a b d g z chain) x y
      ((hr_common_bridge a b d g i).mpr hu) ((hr_common_bridge a b d g j).mpr hv))

theorem hr_finite_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (law : hr_finite Q e o) :
    hr_finite R E O := by
  intro B chain u v hit ne
  obtain ⟨x,i⟩ := d.right u
  obtain ⟨y,j⟩ := d.right v
  have diff : y ≠ x := fun eq => ne (hr_common_equal b d chain hit i j eq)
  obtain ⟨l,m,⟨r,t,k,w,rt⟩,exclude⟩ := law _ (dy_chain_pull a b d g z chain)
    x y ((hr_common_bridge a b d g i).mpr hit) diff
  exact ⟨r,t,rt,fun q => exclude
    ⟨(lub_bridge_norm a b d g k j).mpr q.1,(lub_bridge_norm a b d g j w).mpr q.2⟩⟩

/-- Existence of a common point, stated using only the input relation
    with its compact polarity and an admissible unit. -/
def hr_incident (Q : X → X → Prop) : Prop :=
  ∃ a o, DistinctAxis Q a ∧ po_unit_row Q a ∧
    Origin (po_core Q) o ∧ hr_hit (po_core Q) a o

/-- Existence can be tested in any compact frame of the solution.
    Moving an admissible unit to the marked unit preserves the test. -/
theorem hr_on (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    hr_incident Q ↔ hr_hit R E O := by
  have t := ev_solution_iff.mp (rf_solution_iff.mp h)
  have eq := (po_outputs t).1
  have q := po_equivalence.mpr ⟨e,K,L,t⟩
  have unit := ((rf_selection (rf_exist.mpr ⟨e,K,L,h⟩)).mp h).2.1
  have ax : DistinctAxis (po_core Q) e := (po_pin q e).mpr h.1
  obtain ⟨_,s,T,d,g⟩ := u
  have b : Bridge (po_core Q) R T :=
    ⟨d.left,d.right,fun i j => (eq _ _).trans (d.edge i j)⟩
  constructor
  · rintro ⟨a,o,aa,m,z,law⟩
    obtain ⟨G,k,ae⟩ := ((po_orbit q).2 a e m).mp unit
    have c := po_core_map k
    obtain ⟨y,oy⟩ := c.left o
    obtain ⟨r,yr⟩ := b.left y
    have yo : T y O := s.1.spine.pin ((b.origin yr).mp ((c.origin oy).mp z)) ▸ yr
    exact hr_hit_forward ax s.1.axis b g yo
      (hr_hit_forward ((po_pin q a).mpr aa) ax c ae oy law)
  intro law
  obtain ⟨x,i⟩ := b.right O
  exact ⟨e,x,h.1,unit,(b.origin i).mpr s.1.spine.origin,
    hr_hit_forward s.1.axis ax b.flip g i law⟩

#print axioms hr_common_bridge
#print axioms hr_common_equal
#print axioms hr_hit_forward
#print axioms hr_single_forward
#print axioms hr_finite_forward
#print axioms hr_incident
#print axioms hr_on
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
