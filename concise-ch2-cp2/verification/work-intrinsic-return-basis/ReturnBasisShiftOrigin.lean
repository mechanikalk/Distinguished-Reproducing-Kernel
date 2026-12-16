import ReturnBasisShiftStill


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

/-- If the exceptional row had a loop, its contact class on the
    reference axis would be a singleton. The shift carries this
    class onto the class of the reference. -/
theorem rb_shift_single (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (ro : Radial Q e o) (loop : Q o o) (alone : ∀ u, Q o u → u=o)
    (m : sc_pair Q M N) (ms : M e t) (et : Q e t) (xt : Q x t) : x=e := by
  have ne := rb_shift_live sym sh
  have neq := (rb_shift_off sym no sh).1
  have same := rb_shift_meet sym xt et
  have xe : Same Q e x e := by
    intro b rb
    obtain ⟨z,rz,row⟩ := total_aligned_flip
      ((m.1.2.2 ms b).mp (total_aligned_flip (show Aligned Q e b from
        ⟨b,rb,fun _ => Iff.rfl⟩)))
    have move (a : X) : Q a b ↔ Q a z :=
      ⟨fun h => sym _ _ ((row a).mpr (sym _ _ h)),
        fun h => sym _ _ ((row a).mp (sym _ _ h))⟩
    exact (move x).trans ((same z rz).trans (move e).symm)
  obtain ⟨_,_,p,_,_,oe,_⟩ := sh
  obtain ⟨u,ux⟩ := p.onto x
  have uo := (p.compare ne ux oe).mpr xe
  obtain rfl := alone u (sym _ _ ((uo o ro).mpr loop))
  obtain ⟨_,pin⟩ := (rb_target ne loc (.inl rfl)).resolve_left neq
  exact pin x (dc_parallel_row sym p oe ux (fun _ => Iff.rfl))

theorem rb_shift_no_loop (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (ro : Radial Q e o) (alone : ∀ u, Q o u → u=o) : ¬ Q o o := by
  intro loop
  have ne := rb_shift_live sym sh
  obtain ⟨neq,oe,active⟩ := rb_shift_off sym no sh
  obtain ⟨f,_,quiet⟩ := rb_shift_quiet ne neq loc
  apply active
  intro t rt et
  obtain ⟨M,N,m,ms⟩ := (rb_shift_partner ne loc rt).resolve_left
    (fun eq => oe (eq ▸ sym _ _ et))
  have rf : Radial Q e f := by
    right
    rintro ⟨z,ez,fz⟩
    obtain ⟨b,zb⟩ := m.2.1.1 z
    have bt := sym _ _ ((m.2.2 ms zb).mp ez)
    have be := rb_shift_single sym no sh loc ro loop alone m ms et bt
    subst b
    obtain ⟨v,fv⟩ := m.1.1 f
    obtain ⟨k,rk,fk⟩ := (rb_contact_move (e:=e) sym m fv).mpr
      ⟨e,.inl rfl,(m.2.2 fv zb).mp fz⟩
    exact quiet k rk fk
  rcases rb_shift_partner ne loc rf with eq|⟨_,_,p,ef⟩
  · exact quiet o ro (eq.symm ▸ loop)
  obtain ⟨k,rk,fk⟩ := (rb_contact_move sym p ef).mp ⟨t,rt,et⟩
  exact quiet k rk fk

/-- The origin is forced by a single missing diagonal edge together
    with the local simultaneous return and addressed turns. -/
theorem rb_origin (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) : Origin Q o := by
  obtain ⟨ro,lost⟩ := rb_shift_exception sym no sh loc turn
  have fixed := rb_still_mark (rb_shift_live sym sh) (rb_shift_off sym no sh).1 loc ro lost
  have alone (x : X) (ox : Q o x) := rb_still_only sym no sh loc (rb_still_next sym fixed ox)
  intro x ox
  exact rb_shift_no_loop sym no sh loc ro alone (alone x ox ▸ ox)

#print axioms rb_shift_single
#print axioms rb_shift_no_loop
#print axioms rb_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
