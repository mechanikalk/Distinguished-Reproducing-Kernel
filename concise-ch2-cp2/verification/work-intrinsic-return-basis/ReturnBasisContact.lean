import DualChartEntry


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

theorem rb_contact_reverse (h : sc_turn Q D) : sc_turn Q (fun x y => D y x) :=
  ⟨h.2.1,h.1,fun a b M N p => (h.2.2 a b M N p).symm⟩

/-- A witnessed contact survives either half of an incidence motion.
    Lifting from a row to its radial representative avoids deciding equality. -/
theorem rb_contact_move (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (xy : M x y) :
    (∃ t, Radial Q e t ∧ Q x t) ↔ ∃ t, Radial Q e t ∧ Q y t := by
  have lift {a b} (h : Aligned Q e a) (k : Q b a) : ∃ t, Radial Q e t ∧ Q b t := by
    obtain ⟨t,rt,row⟩ := h
    exact ⟨t,rt,sym _ _ ((row b).mpr (sym _ _ k))⟩
  constructor
  · rintro ⟨t,rt,xt⟩
    obtain ⟨u,tu⟩ := m.2.1.1 t
    exact lift ((m.2.1.2.2 tu e).mp ⟨t,rt,fun _ => Iff.rfl⟩) ((m.2.2 xy tu).mp xt)
  rintro ⟨u,ru,yu⟩
  obtain ⟨t,tu⟩ := m.2.1.2.1 u
  exact lift ((m.2.1.2.2 tu e).mpr ⟨u,ru,fun _ => Iff.rfl⟩) ((m.2.2 xy tu).mpr yu)

/-- One tested inverse image of e for each needed turn suffices. -/
theorem rb_contact_selected (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u, D u e ∧ ((∃ t, Radial Q e t ∧ Q u t) ∨ sx_quiet Q e u)) :
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  have s := sx_graph sym zero ne
  have ho := (s.origin _).mp zero
  have rot := sc_orient s (sc_position s (fun x => by
    obtain ⟨y,D,h,xy,ey,_⟩ := turn x
    exact ⟨y,D,h,xy,ey⟩))
  intro x
  obtain ⟨y,D,h,xy,ey,u,ue,test⟩ := turn x
  have d := (sc_coupled s h).bridge
  have nu := fun z => ne ((s.origin e).mpr ((d.origin ue).mp z))
  have al := (aligned_change s _ _).mp ey
  rcases ax.1 y al with yo|py
  · subst y
    exact .inr fun t _ => (s.origin x).mpr ((d.origin xy).mpr ho) t
  have ny : ¬ Origin (Links (sx_edges Q e o)) y := by
    obtain ⟨M,N,m,ey⟩ := py
    exact fun z => ne ((sc_origin (sc_pair_of s m) ey).mpr ((s.origin y).mpr z))
  obtain ⟨_,_,m,ux⟩ := sc_orbit ho ax rot nu (fun z => ny ((d.origin xy).mp z))
    (four_aligned d.flip ue xy al)
  have move := rb_contact_move (e:=e) sym (sc_pair_of s m) ux
  rcases test with hit|quiet
  · exact .inl (move.mp hit)
  refine .inr ?_
  intro t rt xt
  obtain ⟨a,ra,ua⟩ := move.mpr ⟨t,rt,xt⟩
  exact quiet a ra ua

theorem rb_contact (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (hit : ∀ D, sc_turn Q D → ∃ x, D e x ∧ ((∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)) :
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  apply rb_contact_selected sym zero ne ax
  intro x
  obtain ⟨y,D,d,xy,ey⟩ := turn x
  exact ⟨y,D,d,xy,ey,hit _ (rb_contact_reverse d)⟩

/-- The given predecessor and the two silent layers supply an
    actual contact at the reference. No contact decision is used. -/
theorem rb_reference (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o) (r : sx_return Q e) :
    ∃ t, Radial Q e t ∧ Q e t := by
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  obtain ⟨_,a,_,ao,_,ae,keep⟩ := id step
  have fa : sx_quiet Q f a := fun z rz az =>
    zero z ((keep f ef nf _ _ ao z rz).mp az)
  obtain ⟨t,rt,row⟩ := sx_shorten sym zero ne step r nf ef fa
  exact ⟨t,rt,sym _ _ ((row e).mpr ae)⟩

/-- A radial address alone decides the contact question. -/
theorem rb_contact_of_same (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (base : ∃ t, Radial Q e t ∧ Q e t) (ra : Radial Q e a) (same : Same Q e x a) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  have s := sx_graph sym zero ne
  rcases ax.1 a ⟨_,(s.radial _ _).mp ra,fun _ => Iff.rfl⟩ with eq|pa
  · subst a
    exact .inr fun t rt xt => zero t ((same t rt).mp xt)
  obtain ⟨_,_,m,ea⟩ := pa
  obtain ⟨t,rt,at'⟩ := (rb_contact_move sym (sc_pair_of s m) ea).mp base
  exact .inl ⟨t,rt,(same _ rt).mpr at'⟩

theorem rb_address (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (step : sx_step Q e o) (r : sx_return Q e)
    (hit : ∀ D, sc_turn Q D → ∃ x a, D e x ∧ Radial Q e a ∧ Same Q e x a) :
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  apply rb_contact sym zero ne ax turn
  intro D h
  obtain ⟨x,a,ex,ra,same⟩ := hit D h
  exact ⟨x,ex,rb_contact_of_same sym zero ne ax (rb_reference sym zero ne step r) ra same⟩

theorem rb_address_of (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∀ D, sc_turn Q D → ∃ x a, D e x ∧ Radial Q e a ∧ Same Q e x a := by
  obtain ⟨_,_,cov,_⟩ := ir_names g c
  intro D h
  obtain ⟨x,ex⟩ := h.1 e
  obtain ⟨p,rp,_,same,_⟩ := cov x
  exact ⟨x,p.1,ex,rp,same⟩

#print axioms rb_contact_reverse
#print axioms rb_contact_move
#print axioms rb_contact_selected
#print axioms rb_contact
#print axioms rb_reference
#print axioms rb_contact_of_same
#print axioms rb_address
#print axioms rb_address_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
