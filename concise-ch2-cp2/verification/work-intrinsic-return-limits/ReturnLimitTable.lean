import ReturnLimitStrict
import ReturnLimitReturn
import ReturnLimitColumn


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

/-- Transport the increasing table test to any recovered frame. -/
theorem lim_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    lim_table K e ↔ lim_strict R E F O := by
  have a : DistinctAxis (Links K) e := (rf_again h).1.1
  obtain ⟨r,s,T,d,g⟩ := u
  apply Iff.trans _ (lim_profile_iff r s)
  constructor
  · rintro ⟨x,t,w⟩
    obtain ⟨y,i⟩ := d.left x
    have eq := s.1.spine.pin ((d.origin i).mp t)
    exact lim_forward a s.1.axis d g (eq ▸ i : T x O) w
  intro w
  obtain ⟨x,i⟩ := d.right O
  exact ⟨x,(d.origin i).mpr s.1.spine.origin,lim_forward s.1.axis a d.flip g i w⟩

theorem lim_table_iff (h : rf_solution Q e K L) :
    lim_table K e ↔ lub_test K e := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  exact (lim_frame h u).trans ((lim_equivalence u.1 u.2.1).trans (lub_test_frame u).symm)

theorem lim_necessary (h : rf_solution Q e K L) (a : lim_table K e) :
    lim_wlpo ∧ cb_target K e := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  have c := (lub_test_frame u).mp ((lim_table_iff h).mp a)
  exact ⟨lim_decided_logic u.1 u.2.1 c,(cb_frame h u).mpr (lim_cube u.1 u.2.1 c)⟩

theorem lim_class (h : rf_solution Q e K L) (j : rf_solution R E C D') (a : lim_table K e) :
    lim_table C E ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i) :=
  (lim_table_iff j).trans (lub_class h j ((lim_table_iff h).mp a))

/-- Every possible endpoint is an actual output of both tables, even
    on the original names. The inputs need not be the same. -/
theorem lim_labels (h : rf_solution Q e K L) (a : lim_table K e)
    (z : Origin (Links K) o) (b : lub_cap (Links K) e o t) :
    (∃ x, K x e t) ∧ (∃ y, L y e t) := by
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source h
  obtain ⟨T,d,g,k,l,_⟩ := gp_frame h u
  obtain ⟨v,i⟩ := d.left o
  obtain ⟨w,j⟩ := d.left t
  have p : DistinctAxis (Links K) e := (rf_again h).1.1
  have zo : T o O := u.2.1.1.spine.pin ((d.origin i).mp z) ▸ i
  have cw := (lub_bridge_cap p u.2.1.1.axis d g zo j).mp b
  have fw := ((lub_cap_iff u.1 u.2.1).mp cw).1
  have c := (lub_test_frame u).mp ((lim_table_iff h).mp a)
  obtain ⟨⟨x,_,kx⟩,y,_,ly⟩ := lim_columns u.1 u.2.1 c fw
  obtain ⟨_,ix⟩ := d.right x
  obtain ⟨_,iy⟩ := d.right y
  exact ⟨⟨_,(k ix g j).mpr kx⟩,_,(l iy g j).mpr ly⟩

#print axioms lim_frame
#print axioms lim_table_iff
#print axioms lim_necessary
#print axioms lim_class
#print axioms lim_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
