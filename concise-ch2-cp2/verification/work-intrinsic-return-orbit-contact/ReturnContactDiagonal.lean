import ReturnOrbitReference
import ReturnOrbitResponses


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

/-- A reindexing of the columns by a simultaneous action preserves
the set of points admitting a positive orbit comparison. -/
theorem oc_swap (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (b : uc_base (ProbeHit Q D) e o M) (x : X) :
    (∃ H y, sc_pair Q H H ∧ H x y ∧ Q x y) ↔
    (∃ H y, sc_pair (ProbeHit Q D) H H ∧ H x y ∧ ProbeHit Q D x y) := by
  constructor
  · rintro ⟨H,y,p,xy,h⟩
    obtain ⟨z,zy⟩ := d.1.2.1 y
    exact ⟨_,z,(uc_same_actions sym d b).mp (sc_join p (rb_shift_back d)),
      ⟨y,xy,zy⟩,y,zy,h⟩
  rintro ⟨H,y,p,xy,t,yt,h⟩
  exact ⟨_,t,sc_join ((uc_same_actions sym d b).mpr p) d,⟨y,xy,yt⟩,h⟩

theorem oc_transfer (r : Equivalent Q P) (x : X) :
    (∃ H y, sc_pair Q H H ∧ H x y ∧ Q x y) ↔
    (∃ H y, sc_pair P H H ∧ H x y ∧ P x y) :=
  exists_congr fun _ => exists_congr fun y =>
    and_congr ⟨po_move_pair r,po_move_pair r.reverse⟩ (and_congr Iff.rfl (r x y))

/-- Every legal point has the same test on both faces. Its direct
reading is a single diagonal entry of the second table at the origin. -/
theorem oc_point (s : rf_solution Q e K L) :
    ∃ o, Origin Q o ∧ ∀ x,
      ((∃ H y, sc_pair Q H H ∧ H x y ∧ Q x y) ↔ L x x o) ∧
      ((∃ H y, sc_pair (Links K) H H ∧ H x y ∧ Links K x y) ↔ L x x o) ∧
      ((∃ H y, sc_pair (Links L) H H ∧ H x y ∧ Links L x y) ↔ L x x o) ∧
      (Links L x x ↔ L x x o) ∧
      ((∃ A B, rf_solution Q x A B) ↔ DistinctAxis Q x ∧ L x x o) := by
  obtain ⟨⟨test,o,M,h⟩,_,la⟩ := oc_equation.mp s
  obtain ⟨D,N,d,g,_⟩ := cf_normalize (oc_forward h) ((oc_products h).mp test)
  have c := mt_equivalent.mp (uc_equivalent.mp g)
  have co : co_test Q e o D N := ⟨h.1,d,c⟩
  have eq := (lm_output (er_marked.mp ⟨N,co_marked.mp co⟩) s).1
  let P := ProbeHit Q D
  have lp : Agree L (Dual P e false) :=
    fun x y z => (la x y z).trans (co_original_faces co false x y z)
  obtain ⟨opp,_,b,_,ee,_⟩ := oc_both g eq lp
  obtain ⟨_,_,zero,_⟩ := po_pole_contact (co_motion.mp c)
  obtain ⟨u,eu,hit⟩ := cf_calibrated g.1
  have p := cf_of_base g.1
  have t := cf_opposite p
  have k := (oc_again s).1
  refine ⟨o,(oc_source h).2.1,?_⟩
  intro x
  obtain ⟨y,xy⟩ := t.1.1.1 x
  have px : (∃ H y, sc_pair P H H ∧ H x y ∧ P x y) ↔ L x x o :=
    (oc_share (oc_backward (cf_plain g.1)) t.1 eu hit xy).trans
      ((cf_read p t xy).symm.trans ((zero x x).trans (lp x x o).symm))
  have qx := (oc_swap h.1 d g.1 x).trans px
  have lx := (opp x x).symm.trans ((zero x x).trans (lp x x o).symm)
  exact ⟨qx,(oc_transfer eq x).symm.trans px,
    (oc_share b (sc_refl _) (show e=e from rfl) ee (show x=x from rfl)).trans lx,lx,
    (pc_eligible (oc_exact.mp k) x).trans (and_congr Iff.rfl qx)⟩

#print axioms oc_swap
#print axioms oc_transfer
#print axioms oc_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
