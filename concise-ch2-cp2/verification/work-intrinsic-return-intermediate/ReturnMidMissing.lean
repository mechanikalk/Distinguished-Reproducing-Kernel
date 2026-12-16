import ReturnMidClassify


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

variable {R S T U V : X → X → Prop}


/-- A missing response produces a symmetric table with neither
    diagonal nor antipodal contacts. This identifies the extra
    incidence directly at an intermediate point. -/
theorem mi_missing (du : Partners K L e f o) (grow : ordered_grows K e)
    (cell : K x x d) (no : ∀ w, ¬ Temperature.Response K e f x 3 2 w) :
    ∃ M t, sc_pair (Links K) M (Reverse M) ∧ M e t ∧ M t d ∧
      (¬ ∃ z, ProbeHit (Links K) M z z) ∧ ¬ mi_antipodal (ProbeHit (Links K) M) := by
  have r := datum_returns_at du.1
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨sd,_,nd⟩ := Temperature.diagonal r cell
  obtain ⟨t,ft,tt⟩ := ((ordered_expansion r).mp ⟨e,grow⟩).1 d sd
  obtain ⟨M,N,m,et,td⟩ := (ro_midpoint r nd).mp tt
  have l := mi_lift r m
  have s := mi_self r l ((mi_fixed r l et).mpr ft)
  have g := mi_lift r s
  have impossible {y} (sy : SquareValue (Links K) e f y) (yy : Times (Links K) e f y y d) :
      False := by
    obtain ⟨w,h⟩ := (ordered_heat_cell r cell).mpr ⟨y,sy,yy⟩
    exact no w h
  refine ⟨M,t,s,et,td,?_,?_⟩
  · intro loop
    obtain ⟨b,opp,sb⟩ := (mi_compact r g et).mp ((mi_loop r).mp loop)
    have rb := (norm_square_fixed p sb).1
    obtain ⟨_,bb⟩ := p.product rb rb
    have eq := (ordered_heat_square_sign p ab tt bb).mpr (.inr opp)
    exact impossible sb (eq.symm ▸ bb)
  intro anti
  exact impossible ((mi_hyperbolic du g et).mp ((mi_anti du s).mp anti)) tt

theorem mi_three (du : Partners K L e f o) (grow : ordered_grows K e)
    (cell : K x x d) (no : ∀ w, ¬ Temperature.Response K e f x 3 2 w) :
    let Q := Links K
    ∃ M S t, sc_pair Q Eq (Reverse Eq) ∧ sc_pair Q M (Reverse M) ∧
      sc_pair Q S (Reverse S) ∧ M e t ∧ M t d ∧
      ¬ mi_same Q Eq M ∧ ¬ mi_same Q M S ∧ ¬ mi_same Q S Eq := by
  intro Q
  obtain ⟨M,t,m,et,td,noDiag,noOpp⟩ := mi_missing du grow cell no
  obtain ⟨S,_,s,_,_,loop,_,diff⟩ := mi_minus du
  refine ⟨M,S,t,mi_id Q,m,s,et,td,?_,?_,fun g => diff (mi_flip g)⟩
  · rintro ⟨_,u⟩
    exact noOpp (mi_antipodal_map u (mi_plus du).1)
  rintro ⟨_,v⟩
  exact noDiag (mi_diagonal_map v.flip loop)

#print axioms mi_missing
#print axioms mi_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
