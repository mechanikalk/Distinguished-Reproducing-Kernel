import ReturnTurnAction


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

variable {U V G H : X → X → Prop}

theorem tn_pin (sym : ∀ x y, Q x y → Q y x)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (m : sc_pair Q M N) (ex : M e x) (ay : Aligned Q e y)
    (s : ev_link Q x b y b) : SameRow Q x y := by
  obtain ⟨t,ty⟩ := m.1.2.1 y
  obtain ⟨z,rz,zt⟩ := (m.1.2.2 ty e).mpr ay
  have step : ev_link Q e b t b := tn_action sym (tn_back m) ex ty s
  have eq := cal z rz (ev_trans step (ev_rows (fun k => (zt k).symm) (fun _ => Iff.rfl)))
  subst z
  intro k
  obtain ⟨l,lk⟩ := m.2.1.2.1 k
  exact (m.2.2 ex lk).symm.trans ((zt l).trans (m.2.2 ty lk))

/-- One calibrated column separates *all* rows along the reference
    line. Only a hit in the first row is needed for the live case. -/
theorem tn_distinguish (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ax : pj_axis Q e o) (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (rx : Aligned Q e x) (ry : Aligned Q e y) (s : ev_link Q x b y b) :
    SameRow Q x y := by
  have side {i j : X} (ri : Aligned Q e i) (rj : Aligned Q e j)
      (v : ev_link Q i b j b) (k : X) (hit : Q i k) : Q j k := by
    obtain ⟨a,ra,row⟩ := ri
    rcases ax a ra with eq|⟨⟨_,_,m,ea⟩,_⟩
    · subst a
      exact False.elim (zero k ((row k).mpr hit))
    have link := ev_trans (ev_rows row (fun _ => Iff.rfl)) v
    exact (tn_pin sym cal m ea rj link k).mp ((row k).mpr hit)
  exact fun k => ⟨side rx ry s k,side ry rx (ev_reverse s) k⟩

#print axioms tn_pin
#print axioms tn_distinguish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
