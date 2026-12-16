import ReturnExcModels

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


local notation "L" => Links K

/-- If k meets the axis, every k projection has a representative
    on that axis. This uses no survival of a transverse contact. -/
theorem gr_foot (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (rot : Orient K e) (nf : ¬ Origin L f) (ef : sx_quiet L e f)
    (test : ∀ z, (∃ t, Radial L e t ∧ L z t) ∨ sx_quiet L e z)
    (nk : ¬ Origin L k) (hit : ∃ t, Radial L e t ∧ L k t) (x : X) :
    ∃ w, Same L f o w ∧ Same L k x w := by
  have finish {a : X} (fa : Same L f o a) (xa : Same L k x a) :
      ∃ w, Same L f o w ∧ Same L k x w := ⟨a,fa,xa⟩
  rcases tr_test ho ne ax rot test nk x with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    have nb : ¬ Origin L b := fun h => h _ (links_swap yb)
    have pb := sc_orbit ho ax rot nk nb (show Aligned L k b from ⟨b,rb,fun _ => Iff.rfl⟩)
    obtain ⟨_,_,m,kb⟩ := id pb
    obtain ⟨v,tv⟩ := m.2.1.1 t
    obtain ⟨a,ra,row⟩ := (m.2.1.2.2 tv e).mp ⟨t,rt,fun _ => Iff.rfl⟩
    have ab := (row b).mpr (links_swap ((m.link kb tv).mp kt))
    have pa := sc_at ho ax (fun h => h _ ab)
      (show Aligned L e a from ⟨a,ra,fun _ => Iff.rfl⟩)
    have ex : Same L e o f :=
      fun z rz => ⟨fun h => (ho z h).elim,fun h => (ef z rz h).elim⟩
    have af := (cm_partner_same pa o f).mpr ex
    have off := sc_reverse ho ax rot nf (x:=a) (fun z rz h => ho z ((af z rz).mpr h))
    exact finish (fun z rz => ⟨fun h => (ho z h).elim,fun h => (off z rz h).elim⟩)
      ((cm_partner_same pb x a).mp (rb_shift_meet (fun _ _ => links_swap) yb ab))
  exact finish ident (fun z rz => ⟨fun h => (quiet z rz h).elim,fun h => (ho z h).elim⟩)

#print axioms gr_foot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
