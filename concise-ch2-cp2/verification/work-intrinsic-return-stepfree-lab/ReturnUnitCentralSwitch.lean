import ReturnUnitCentralMap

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

/-- Keep the norm-one shell and reverse every other shell. This action
    is defined by the pairing and needs no ordering on scalars. -/
def mg_central_switch (Q : X → X → Prop) (e o x y : X) :=
  (Projective.pairing Q e x x e ∧ SameRow Q x y) ∨
  (¬ Projective.pairing Q e x x e ∧ IntrinsicSum Q x y o)

theorem mg_central_switch_total (p : Spine Q e f o) (x : X) :
    ∃ y, mg_central_switch Q e o x y := by
  obtain ⟨a,ra,w,_⟩ := pair_value p x x
  rcases Relational.axis_decision p ra (.inl rfl) with eq|ne
  · exact ⟨x,.inl ⟨eq ▸ w,fun _ => Iff.rfl⟩⟩
  obtain ⟨y,neg⟩ := (negate_bridge p).left x
  exact ⟨y,.inr ⟨fun h => ne (pair_unique p w h),neg⟩⟩

theorem mg_central_switch_norm (p : Spine Q e f o) (m : mg_central_switch Q e o x y) :
    ∀ a, Projective.pairing Q e x x a ↔ Projective.pairing Q e y y a := by
  rcases m with ⟨_,r⟩|⟨_,neg⟩
  · have t : SameRow Q y x := fun k => (r k).symm
    exact fun _ => ⟨pure_act_pair p r r,pure_act_pair p t t⟩
  exact negate_pairing p neg neg

theorem mg_central_switch_reverse (p : Spine Q e f o) (m : mg_central_switch Q e o x y) :
    mg_central_switch Q e o y x := by
  have eq := mg_central_switch_norm p m e
  exact m.imp (fun h => ⟨eq.mp h.1,fun k => (h.2 k).symm⟩)
    (fun h => ⟨fun z => h.1 (eq.mpr z),negate_reverse p h.2⟩)

theorem mg_central_switch_single (p : Spine Q e f o)
    (m : mg_central_switch Q e o x y) (n : mg_central_switch Q e o x z) :
    SameRow Q y z := by
  rcases m with ⟨h,r⟩|⟨h,t⟩
  · have k := n.resolve_right (fun h' => h'.1 h)
    exact fun j => (r j).symm.trans (k.2 j)
  exact (negate_bridge p).same_row t (n.resolve_left (fun h' => h h'.1)).2

theorem mg_central_switch_commutes (s : Start Q e f o) :
    mg_central Q e (mg_central_switch Q e o) := by
  have p := s.1.spine
  intro D d x u v a b m xv ua n
  have g := ix_pair_bridge s d
  have test := d.2.2 xv xv e
  apply mg_central_switch_single p _ n
  rcases m with ⟨h,r⟩|⟨h,t⟩
  · refine .inl ⟨test.mp h,?_⟩
    intro k
    obtain ⟨l,w⟩ := g.right k
    exact (g.edge xv w).symm.trans ((r l).trans (g.edge ua w))
  have pr := (probe_symmetry_iff p).mpr d
  have pull : ev_pull Q D := by
    refine ⟨pr.1,?_⟩
    intro k
    obtain ⟨l,w⟩ := pr.2.1 k
    exact ⟨l,fun h => pr.2.2 h w⟩
  exact .inr ⟨fun k => h (test.mpr k),ev_pull_add p pull xv ua (p.bridge_pin g) t⟩

/-- The point with both coordinates equal to the unit has norm
    one plus one. It moves, whereas the unit is fixed. -/
theorem mg_central_switch_moves (p : Spine Q e f o) :
    mg_central_switch Q e o e e ∧ ∃ x y, Grid Q e f e e x ∧
      mg_central_switch Q e o x y ∧ ¬ SameRow Q x y := by
  have re : Radial Q e e := .inl rfl
  have ee := (slot_axes p (p.row_zero re)).1
  obtain ⟨x,g⟩ := p.incidence.make p.moves re re
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨t,plus⟩ := ops.sum_exists p.origin re re
  have un := p.unit_left re
  have xx := pair_grid p g g (adjoint_unit p) (adjoint_unit p) un un plus
  have ne : ¬ Projective.pairing Q e x x e := by
    intro u
    have neg : Plus Q e f e e e := pair_unique p xx u ▸ plus
    exact p.unit ((ops.cancel p.origin neg (ops.plus_zero re p.origin)).symm ▸ p.origin)
  obtain ⟨y,neg⟩ := (negate_bridge p).left x
  refine ⟨.inl ⟨ee,fun _ => Iff.rfl⟩,x,y,g,.inr ⟨ne,neg⟩,?_⟩
  intro row
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g gy row
  exact p.not_two ⟨o,p.origin,(negate_coords p g gy neg).1⟩

/-- Even reversible, norm-preserving, single-valued actions commuting
    with every pairing isometry can fail homogeneity. -/
theorem mg_central_counterexample (s : Start Q e f o) :
    ∃ M, (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧
      (∀ {x y z}, M x y → M x z → SameRow Q y z) ∧
      (∀ {x y}, M x y → ∀ a, Projective.pairing Q e x x a ↔ Projective.pairing Q e y y a) ∧
      mg_central Q e M ∧ mg_central_involutive Q M ∧
      ¬ mg_central_line Q e M ∧ ¬ ev_pull Q M := by
  have p := s.1.spine
  have c : mg_central Q e (mg_central_switch Q e o) := mg_central_switch_commutes s
  have all := mg_central_switch_total p
  have no : ¬ mg_central_line Q e (mg_central_switch Q e o) := by
    intro l
    obtain ⟨ee,x,_,_,m,n⟩ := mg_central_switch_moves p
    exact n (pj_same p (mg_central_one Q e x) (mg_central_scale s all c l ee m))
  refine ⟨_,all,?_,fun a b => mg_central_switch_single p a b,
    fun h => mg_central_switch_norm p h,c,
    fun a b => mg_central_switch_single p b (mg_central_switch_reverse p a),
    no,fun h => no (mg_central_line_of_pull p h)⟩
  intro y
  obtain ⟨x,m⟩ := all y
  exact ⟨x,mg_central_switch_reverse p m⟩

#print axioms mg_central_switch
#print axioms mg_central_switch_total
#print axioms mg_central_switch_norm
#print axioms mg_central_switch_reverse
#print axioms mg_central_switch_single
#print axioms mg_central_switch_commutes
#print axioms mg_central_switch_moves
#print axioms mg_central_counterexample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
