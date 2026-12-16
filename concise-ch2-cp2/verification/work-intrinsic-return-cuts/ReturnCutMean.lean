import ReturnCutBounds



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


/-- An explicitly supplied arithmetic mean has the same interval and
    square bounds as the one constructed from the two legs. -/
theorem kc_avg (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (g : fr_path K e f o x y d) (da : Plus (Links K) e f a a d) :
    SquareValue (Links K) e f a ∧ NormBelow (Links K) e f t a ∧
    NormBelow (Links K) e f a e ∧
    ∃ u, Times (Links K) e f a a u ∧ NormBelow (Links K) e f t u := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨b,u,db,sb,tb,be,bb,tu⟩ := ct_avg r ox g
  have idd := norm_refl p da.1
  have eq := norm_antisymm p ((kc_double p anc ab da db).mp idd)
    ((kc_double p anc ab db da).mp idd)
  subst b
  exact ⟨sb,tb,be,u,bb,tu⟩

/-- The original overlap is a lower bound. Its nonvanishing forces
    any greatest bound to be positive in the represented order. -/
theorem kc_interval (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (cut : kc_cut K e f o x h) :
    SquareValue (Links K) e f h ∧ ¬ Origin (Links K) h ∧
    NormBelow (Links K) e f t h ∧ NormBelow (Links K) e f h e := by
  obtain ⟨p,anc,_⟩ := geometry r
  have th := cut.2 t (fun _ _ _ g da => (kc_avg r ox g da).2.1)
  obtain ⟨_,s,v⟩ := th
  have st := (fr_interval r ox).1
  obtain ⟨_,g⟩ := fr_start r x
  obtain ⟨a,_,da,_,_,ae,_⟩ := ct_avg r ox g
  exact ⟨square_sum p anc st s v,norm_sum_live p st s (fr_live r ox) v,
    ⟨_,s,v⟩,norm_trans p anc (cut.1 o _ a g da) ae⟩

/-- For every observed average a, t/a is a lower bound on *all*
    observed averages, since t ≤ a b for any two such averages. -/
theorem kc_dual (r : ReturnsAt K e f o) (ox : ReadS K o x t)
    (g : fr_path K e f o x y d) (da : Plus (Links K) e f a a d)
    (ak : Times (Links K) e f a k t) : kc_lower K e f o x k := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨sa,_,_,_,aa,tu⟩ := kc_avg r ox g da
  have na := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr ak)
    (fr_live r ox)).1
  intro z j b path db
  obtain ⟨sb,_,_,_,bb,tv⟩ := kc_avg r ox path db
  obtain ⟨_,mul⟩ := p.product (product_axes aa).1 (product_axes bb).1
  exact (norm_mul_iff p (unit_central ab) sa na ak mul).mp
    (ct_mixed p anc ab sa sb (fr_interval r ox).1 aa bb tu tv mul)

#print axioms kc_avg
#print axioms kc_interval
#print axioms kc_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
