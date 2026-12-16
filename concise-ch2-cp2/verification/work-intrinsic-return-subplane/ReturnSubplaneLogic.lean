import ReturnSubplaneForms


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
variable {e f o x y z : X}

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


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable (s : Start Q e f o) (t : Start R E F O) (m : gp_axis Q e f R E F T)
include s t m

theorem gp_logic_plus :
    ir_carry (gp_grid Q e f R E F T) (Projective.plus Q e) (Projective.plus R E) := by
  intro _ _ _ _ _ _ i j k
  constructor
  · intro h
    exact (gp_plus s t m (gp_grid_left s t m i h.1) (gp_grid_left s t m j h.2.1)
      (gp_grid_left s t m k h.2.2.1)).mp h
  intro h
  exact (gp_plus s t m (gp_grid_right s t m i h.1) (gp_grid_right s t m j h.2.1)
    (gp_grid_right s t m k h.2.2.1)).mpr h

theorem gp_logic_times :
    ir_carry (gp_grid Q e f R E F T) (Projective.times Q e) (Projective.times R E) := by
  intro _ _ _ _ _ _ i j k
  constructor
  · intro h
    exact (gp_times s t m (gp_grid_left s t m i h.1) (gp_grid_left s t m j h.2.1)
      (gp_grid_left s t m k h.2.2.1)).mp h
  intro h
  exact (gp_times s t m (gp_grid_right s t m i h.1) (gp_grid_right s t m j h.2.1)
    (gp_grid_right s t m k h.2.2.1)).mpr h

/-- The sum in the target lies in the image whenever its two inputs do.
    Compute in the source and compare the two target outputs. -/
theorem gp_logic_sum (i : T x x') (j : T y y')
    (h : Projective.plus R E x' y' z') :
    ∃ z, T z z' ∧ Projective.plus Q e x y z := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨z,u⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (gp_left m i) (gp_left m j)
  obtain ⟨_,k⟩ := gp_total m u.1
  have eq := q.incidence.single q.moves ((gp_add m i j k).mp u)
    ((q.incidence.projective_plus q.moves _ _ _).mp h)
  exact ⟨z,eq ▸ k,(p.incidence.projective_plus p.moves _ _ _).mpr u⟩

theorem gp_logic_product (i : T x x') (j : T y y')
    (h : Projective.times R E x' y' z') :
    ∃ z, T z z' ∧ Projective.times Q e x y z := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨z,u⟩ := p.product (gp_left m i) (gp_left m j)
  obtain ⟨_,k⟩ := gp_total m (product_axis u)
  have eq := q.incidence.rays.single ((gp_mul m i j k).mp u)
    ((q.incidence.projective_times q.moves _ _ _).mp h)
  exact ⟨z,eq ▸ k,(p.incidence.projective_times p.moves _ _ _).mpr u⟩

/-- Transport the counter and running product together. -/
theorem gp_logic_forward (i : T x x') (h : Projective.exponent Q e x y z) :
    ∃ a b, T y a ∧ T z b ∧ Projective.exponent R E x' a b := by
  apply h.2 (fun c d => ∃ a b, T c a ∧ T d b ∧ Projective.exponent R E x' a b)
  · intro u origin
    obtain rfl := s.1.spine.pin origin
    exact ⟨O,E,gp_zero s t m,gp_one m,gp_right m i,Projective.RecGraph.zero t.1.spine.origin⟩
  rintro _ _ _ _ ⟨a,b,ta,tb,v⟩ inc mul
  obtain ⟨c,tc⟩ := gp_total m inc.2.2.1
  obtain ⟨d,td,prod⟩ := gp_product s t m tb i mul
  exact ⟨c,d,tc,td,v.1,v.2.next ((gp_plus s t m ta (gp_one m) tc).mp inc) prod⟩

/-- The initial counter and product are in the image. Closure under
    addition and multiplication keeps every subsequent pair there. -/
theorem gp_logic_reverse (i : T x x') (h : Projective.exponent R E x' y' z') :
    ∃ a b, T a y' ∧ T b z' ∧ Projective.exponent Q e x a b := by
  apply h.2 (fun c d => ∃ a b, T a c ∧ T b d ∧ Projective.exponent Q e x a b)
  · intro u origin
    obtain rfl := t.1.spine.pin origin
    exact ⟨o,e,gp_zero s t m,gp_one m,gp_left m i,Projective.RecGraph.zero s.1.spine.origin⟩
  rintro _ _ _ _ ⟨a,b,ta,tb,v⟩ inc mul
  obtain ⟨c,tc,step⟩ := gp_logic_sum s t m ta (gp_one m) inc
  obtain ⟨d,td,prod⟩ := gp_logic_product s t m tb i mul
  exact ⟨c,d,tc,td,v.1,v.2.next step prod⟩

theorem gp_logic_exponent :
    ir_carry (gp_grid Q e f R E F T) (Projective.exponent Q e) (Projective.exponent R E) := by
  intro _ _ _ _ _ _ i j k
  constructor
  · intro h
    obtain ⟨_,_,ta,tb,v⟩ := gp_logic_forward s t m (gp_grid_left s t m i h.1) h
    have a := gp_single m ta (gp_grid_left s t m j (gp_left m ta))
    have b := gp_single m tb (gp_grid_left s t m k (gp_left m tb))
    exact a ▸ b ▸ v
  intro h
  obtain ⟨_,_,ta,tb,v⟩ := gp_logic_reverse s t m (gp_grid_right s t m i h.1) h
  have a := gp_inj m ta (gp_grid_right s t m j (gp_right m ta))
  have b := gp_inj m tb (gp_grid_right s t m k (gp_right m tb))
  exact a ▸ b ▸ v

theorem gp_logic_either :
    ir_carry (gp_grid Q e f R E F T) (Projective.either Q e) (Projective.either R E) := by
  intro _ _ _ _ _ _ i j k
  have add : ir_carry (gp_grid Q e f R E F T) (Projective.plus Q e) (Projective.plus R E) :=
    gp_logic_plus s t m
  have mul : ir_carry (gp_grid Q e f R E F T) (Projective.times Q e) (Projective.times R E) :=
    gp_logic_times s t m
  refine and_congr (mul i i i) (and_congr (mul j j j) ⟨?_,?_⟩)
  · rintro ⟨a,b,u,v,w⟩
    obtain ⟨_,ta⟩ := gp_grid_total s t m a
    obtain ⟨_,tb⟩ := gp_grid_total s t m b
    exact ⟨_,_,(add i j ta).mp u,(mul i j tb).mp v,(add tb k ta).mp w⟩
  rintro ⟨_,_,u,v,w⟩
  have a := gp_grid_right s t m i u.1
  have b := gp_grid_right s t m j u.2.1
  obtain ⟨_,ta,ha⟩ := gp_logic_sum s t m a b u
  obtain ⟨_,tb,hb⟩ := gp_logic_product s t m a b v
  exact ⟨_,_,ha,hb,(add (gp_grid_axis s t m tb) k (gp_grid_axis s t m ta)).mpr w⟩

/-- A subplane preserves and reflects the seven operations even when
    its scalar image is a proper subset of the target axis. -/
theorem gp_logic : ir_carry_ops (gp_grid Q e f R E F T) Q R e E := by
  have add : ir_carry (gp_grid Q e f R E F T) (Projective.plus Q e) (Projective.plus R E) :=
    gp_logic_plus s t m
  have mul : ir_carry (gp_grid Q e f R E F T) (Projective.times Q e) (Projective.times R E) :=
    gp_logic_times s t m
  exact ⟨add,fun i j k => add j k i,mul,gp_logic_exponent s t m,
    fun i j k => and_congr (mul i i i) (and_congr (mul j j j) (mul i j k)),
    gp_logic_either s t m,fun i j => mul i j (gp_grid_axis s t m (gp_one m))⟩

#print axioms gp_logic_plus
#print axioms gp_logic_times
#print axioms gp_logic_sum
#print axioms gp_logic_product
#print axioms gp_logic_forward
#print axioms gp_logic_reverse
#print axioms gp_logic_exponent
#print axioms gp_logic_either
#print axioms gp_logic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
