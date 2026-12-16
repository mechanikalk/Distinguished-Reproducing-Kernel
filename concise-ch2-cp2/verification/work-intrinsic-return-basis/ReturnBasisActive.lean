import ReturnBasisFixed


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

/-- A loop at both marks would make every neighbor of e equal to e.
    Then a live transverse point can neither move nor be the origin. -/
theorem rb_apart (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x)
    (ee : Q e e) : Origin Q o := by
  have sym := h.1
  have sh := h.2.1
  have loc := h.2.2.1
  have ne := rb_shift_live sym sh
  obtain ⟨ro,neq,_⟩ := rb_exception h moves
  have fixed := rb_unique_still h moves
  have alone (x : X) (ox : Q o x) : x=o :=
    (fixed x).mp (rb_still_next sym ((fixed o).mpr rfl) ox)
  intro y oy
  have loop : Q o o := alone _ oy ▸ oy
  have only (t : X) (et : Q e t) : t=e := by
    obtain ⟨_,_,p,_,_,oe,_⟩ := sh
    obtain ⟨u,ut⟩ := p.onto t
    have uo := (p.compare ne ut oe).mpr (rb_shift_meet sym (sym _ _ et) ee)
    obtain rfl := alone u (sym _ _ ((uo o ro).mpr loop))
    obtain ⟨_,pin⟩ := (rb_target ne loc (.inl rfl)).resolve_left neq
    exact pin t (dc_parallel_row sym p oe ut (fun _ => Iff.rfl))
  obtain ⟨f,_,quiet⟩ := rb_shift_quiet ne neq loc
  have rf : Radial Q e f := .inr fun ⟨_,et,ft⟩ => quiet e (.inl rfl) (only _ et ▸ ft)
  rcases rb_shift_partner ne loc rf with eq|⟨_,_,p,ef⟩
  · exact quiet o ro (eq.symm ▸ loop)
  obtain ⟨t,rt,ft⟩ := (rb_contact_move (e:=e) sym p ef).mp ⟨e,.inl rfl,ee⟩
  exact quiet _ rt ft

/-- The proof of the isolated point uses only the local tests.
    Any edge at o would rule out the loop at e, which in turn rules out the edge. -/
theorem rb_zero (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) : Origin Q o := by
  intro t ot
  have no : ¬ Q e e := fun ee => rb_apart h moves ee t ot
  exact rb_origin h.1 no h.2.1 h.2.2.1 (rb_selected h) t ot

theorem rb_previous (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) :
    ir_base Q e o ∧ sc_cycle Q e o := rb_at_origin h (rb_zero h moves)

theorem rb_no_loop (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) (x : X) :
    ¬ Q x x := by
  obtain ⟨g,c⟩ := rb_previous h moves
  exact rb_clean g c x

#print axioms rb_apart
#print axioms rb_zero
#print axioms rb_previous
#print axioms rb_no_loop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
