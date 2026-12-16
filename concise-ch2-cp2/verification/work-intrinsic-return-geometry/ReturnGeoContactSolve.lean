import ReturnGeoContactOrigin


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
/-- The alternatives at each point can be phrased without a turn.
    The second branch uses only the reference profile of o. -/
theorem ge_contact_test (g : ir_base Q e o) :
    ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x o := by
  obtain ⟨_,zero,_,_,test⟩ := g
  intro x
  exact (test x).imp id fun q t rt =>
    ⟨fun v => (q _ rt v).elim,fun v => (zero _ v).elim⟩

theorem ge_contact_solve (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x o) :
    ir_base Q e o ∧ sc_cycle Q e o := by
  have off := ge_contact_off sym neq sh loc test
  have zero := ge_contact_origin sym neq sh loc turn off
  have ne := rb_shift_live sym sh
  have ax := rb_orbit sym zero ne loc
  have rot : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y := by
    intro x
    obtain ⟨y,D,d,xy,ey⟩ := turn x
    exact ⟨y,D,rb_turn_of sym d,xy,ey⟩
  apply rb_solve sym zero ne (rb_shift_step sym zero sh rot ax) rot _ loc
  intro x
  exact (test x).imp id fun same t rt v => zero t ((same t rt).mp v)

/-- At coincident marks the profile alternative forces every point
    to have contact. All radial targets then take the exception. -/
theorem ge_contact_equal (sym : ∀ x y, Q x y → Q y x)
    (sh : rb_shift Q e e) (loc : rb_local Q e e)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x e) :
    ∀ x y, Q x y := by
  have ne := rb_shift_live sym sh
  have ee : Q e e := by
    obtain ⟨_,_,p,ae,hit,ee,_⟩ := sh
    exact ((p.compare ne ae ee).mpr ident e (.inl rfl)).mp hit
  have active (x : X) : ∃ a, Radial Q e a ∧ Q x a := by
    rcases test x with h|same
    · exact h
    exact ⟨e,.inl rfl,(same e (.inl rfl)).mpr ee⟩
  have none (x : X) (q : sx_quiet Q e x) : False :=
    (active x).elim fun a h => q a h.1 h.2
  have pin (a : X) (r : Radial Q e a) : a=e := by
    rcases loc a a r r with eq|eq|⟨_,_,_,_,_,_,_,_,_,_,w,sa,_⟩
    · exact eq
    · exact eq
    obtain ⟨_,run,_,_⟩ := rb_trace w
    have live := sc_layer run (fun A => ∀ t, A t → False)
      none (fun _ prev _ ⟨b,_,s,_⟩ => prev b s)
    exact (live a sa).elim
  have hit (x : X) : Q x e := by
    obtain ⟨a,r,xa⟩ := active x
    exact pin _ r ▸ xa
  intro x z
  obtain ⟨y,D,d,xy,⟨b,br,row⟩⟩ := turn x
  have ey : SameRow Q e y := pin b br ▸ row
  obtain ⟨v,zv⟩ := d.1 z
  exact (d.2.2.1 xy zv).mpr ((ey v).mp (sym _ _ (hit v)))

/-- The projection alternative decouples completely from the turns
    and restores the previous, stronger addresses in every case. -/
theorem ge_contact_iff :
    rb_constraints Q e o ↔
    (∀ x y, Q x y → Q y x) ∧ rb_shift Q e o ∧ rb_local Q e o ∧
    (∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x o := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,h.2.2.1,?_,?_⟩
    · intro x
      obtain ⟨y,D,d,xy,ey,_⟩ := h.2.2.2 x
      exact ⟨y,D,d,xy,ey⟩
    rcases rr_decide h with eq|neq
    · exact fun x => .inl ⟨e,.inl rfl,rr_equal h eq x e⟩
    exact ge_contact_test (rr_previous h neq).1
  rintro ⟨sym,sh,loc,turn,test⟩
  have ne := rb_shift_live sym sh
  have finish (eq : e=o) : rb_constraints Q e o := by
    subst o
    exact rr_full (ge_contact_equal sym sh loc turn test) e
  rcases loc e e (.inl rfl) (.inl rfl) with eq|eq|⟨_,_,_,_,S,_,_,_,_,_,w,hit,ret⟩
  · exact finish eq
  · exact finish eq
  obtain ⟨_,r,_⟩ := rb_trace w
  obtain ⟨f,_,q⟩ := sx_live ne ⟨S,sc_layer r,hit,fun x hx => ⟨x,ret x hx,fun _ => Iff.rfl⟩⟩
  have neq : e≠o := fun eq => q e (.inl rfl) (rr_equal (finish eq) eq f e)
  obtain ⟨g,c⟩ := ge_contact_solve sym neq sh loc turn test
  exact rb_conditions g c

#print axioms ge_contact_test
#print axioms ge_contact_solve
#print axioms ge_contact_equal
#print axioms ge_contact_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
