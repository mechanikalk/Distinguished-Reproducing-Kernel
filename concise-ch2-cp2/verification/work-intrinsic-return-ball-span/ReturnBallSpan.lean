import ReturnBallRange
import ReturnBallDifference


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

theorem bs_axis_test (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L) (x : X) :
    Radial Q e x ↔ bs_six Q e (bs_axis Q e L) x := by
  constructor
  · exact bs_build h s (fun _ v _ w => bs_backward h s ((rf_seen (rf_forward h).1).mp obs).2 v w)
  rintro ⟨_,_,_,_,ax⟩
  exact ax.2.1

theorem bs_six_sub {V : X → Prop} (sub : ∀ i j k, U i → U k → Projective.plus Q e i j k → U j)
    (incl : ∀ i, V i → U i) (d : bs_six Q e V x) : U x := by
  obtain ⟨a,b,ha,hb,plus⟩ := d
  exact sub a x b (bs_second_sub sub incl ha) (bs_second_sub sub incl hb) plus

theorem bs_axis_span (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (sub : ∀ i j k, U i → U k → Plus Q e f i j k → U j)
    (cover : ∀ i, bs_axis Q e L i → U i) : ∀ x, Radial Q e x → U x :=
  fun x rx => bs_six_sub (fun i j k a c b => sub i j k a c
    ((s.1.spine.incidence.projective_plus s.1.spine.moves _ _ _).mp b))
    cover ((bs_axis_test h s obs x).mp rx)

theorem bs_move_second (g : Bridge Q R T) (op : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (hit : ∀ x y, T x y → (U x ↔ V y)) (a : T x I) :
    bs_second Q e U x ↔ bs_second R E V I :=
  ir_carry_exists g fun i => ir_carry_exists g fun j => ir_carry_exists g fun k =>
  ir_carry_exists g fun l => ir_carry_exists g fun m =>
    and_congr (hit _ _ i) (and_congr (hit _ _ j) (and_congr (hit _ _ k)
      (and_congr (op i l j) (and_congr (op j m k) (op l a m)))))

theorem bs_move_six (g : Bridge Q R T) (op : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (hit : ∀ x y, T x y → (U x ↔ V y)) (a : T x I) :
    bs_six Q e U x ↔ bs_six R E V I :=
  ir_carry_exists g fun i => ir_carry_exists g fun j =>
    and_congr (bs_move_second g op hit i) (and_congr (bs_move_second g op hit j) (op i a j))

theorem bs_move_open (g : Bridge (Links K) R T) (l : ir_carry T L C) (a : T x I) :
    bs_open (Links K) L x ↔ bs_open R C I :=
  ir_carry_exists g fun i => ir_carry_exists g fun j =>
    and_congr (dc_interior_map g (fun _ _ => links_swap) i)
      (and_congr (dc_interior_map g (fun _ _ => links_swap) j) (l i j a))

theorem bs_move_axis (g : Bridge (Links K) R T) (l : ir_carry T L C)
    (ax : ∀ x y, T x y → (Radial (Links K) e x ↔ Radial R E y)) (a : T x I) :
    bs_axis (Links K) e L x ↔ bs_axis R E C I :=
  ir_carry_exists g fun i => ir_carry_exists g fun j =>
    and_congr (ax _ _ i) (and_congr (ax _ _ j)
      (and_congr (dc_interior_map g (fun _ _ => links_swap) i)
        (and_congr (dc_interior_map g (fun _ _ => links_swap) j) (l i j a))))

#print axioms bs_axis_test
#print axioms bs_six_sub
#print axioms bs_axis_span
#print axioms bs_move_second
#print axioms bs_move_six
#print axioms bs_move_open
#print axioms bs_move_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
