import SignedDiagConserve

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {A : X → X → X → Prop} {M : X → X → Prop}

/-- Transfer centrality to the canonical compact table. The input
    table need only recognize incidence and be closed on its diagonal. -/
theorem sd_select_commute (g : DiagonalClosed (Links K) K e f o)
    (r : ReturnsAt A e f o) (eq : Equivalent (Links K) (Links A)) (h : sd_commutes K M) :
    sd_commutes A M := by
  intro D tr x u v a b xu xv ua vb
  have t : Transport K D := ⟨tr.1,tr.2.1,fun {x y u v} dx dy =>
    g.1.probes x y u v (probes_under eq.reverse (((r.source.transport_probes D).mp tr).2.2 dx dy))⟩
  have row : SameRow (Links A) a b := fun z => (eq a z).symm.trans
    ((g.1.zero_label a z).trans ((h D t xu xv ua vb z o).trans
      ((g.1.zero_label b z).symm.trans (eq b z))))
  exact fun y d => r.rows.2.2 row (show SameRow (Links A) y y from fun _ => Iff.rfl) d

theorem sd_select_square (g : DiagonalClosed (Links K) K e f o)
    (r : ReturnsAt A e f o) (eq : Equivalent (Links K) (Links A))
    {L : X → X → X → Prop} (test : sd_reproduce K L) (cell : L x x d)
    (nd : ¬ Origin (Links A) d) : ∃ z, Times (Links A) e f z z d := by
  obtain ⟨M,N,z,cm,cn,sym,keep,ez,zd⟩ := test o e g.1.unit x d cell
    (fun h => nd (h.symm ▸ r.spine.origin))
  have edge {i j k l} (a : M i k) (b : N j l) : Links A i j ↔ Links A k l :=
    (eq _ _).symm.trans ((g.1.zero_label _ _).trans ((keep a b).trans
      ((g.1.zero_label _ _).symm.trans (eq _ _))))
  exact ⟨z,sd_binary_square r cm cn (sd_select_commute g r eq sym) edge ez zd⟩

theorem sd_select_incidence (g : DiagonalClosed (Links K) K e f o)
    (test : sd_reproduce K (Dual (Links K) e false)) : contact_repeat (Links K) := by
  obtain ⟨r,eq⟩ := tests_return g.tests
  obtain ⟨p,_,ab,_⟩ := geometry r
  apply (contact_incidence r eq).mpr
  apply (sd_radius_history r).mpr
  intro h a sn gap
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr gap).2.1
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    exact ⟨_,p.times_zero_left ra⟩
  obtain ⟨x,b,c,d,_,cell,nd,aa,ba,cd⟩ := sd_negative_cell p sn gap na
  obtain ⟨_,zz⟩ := sd_select_square g r eq test ((eq.dual e false _ _ _).mpr cell) nd
  exact sd_negative_cancel p ab aa ba cd zz

theorem sd_select_iff :
    (ReturnsAt K e f o ∧ script_sign_history K) ↔
      contact_least (Links K) K e f o ∧ sd_reproduce K (Dual (Links K) e false) := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨contact_least_of_history r h (fun _ _ => Iff.rfl),
      (sd_conserve_history (partner_from_return r)).mpr h⟩
  rintro ⟨l,t⟩
  exact contact_characterization.mpr ⟨sd_select_incidence l.1.1 t,l⟩

theorem sd_select_build (g : DiagonalClosed (Links K) K e f o)
    (test : sd_reproduce K (Dual (Links K) e false)) :
    let Q := Links K
    let A := Dual Q e true
    Partners A (Dual Q e false) e f o ∧ Equivalent Q (Links A) ∧
    ReturnsAt A e f o ∧ script_sign_history A ∧ contact_least Q A e f o ∧
    (∀ L, contact_least Q L e f o → Agree L A) :=
  contact_construct (dual_tests_start.mp g.tests) (sd_select_incidence g test)

#print axioms sd_select_commute
#print axioms sd_select_square
#print axioms sd_select_incidence
#print axioms sd_select_iff
#print axioms sd_select_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
