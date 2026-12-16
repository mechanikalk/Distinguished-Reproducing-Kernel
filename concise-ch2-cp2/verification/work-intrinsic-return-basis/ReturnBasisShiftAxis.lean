import ReturnBasisContact
import ReturnBasisShift
import ReturnBasisWalk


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

theorem rb_shift_off (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) :
    e≠o ∧ ¬ Q o e ∧ ¬ sx_quiet Q e e := by
  have ne := rb_shift_live sym sh
  obtain ⟨M,a,m,ao,ae,oe,one⟩ := sh
  refine ⟨?_,?_,?_⟩
  · intro eq
    subst o
    exact no (((m.compare ne ao oe).mpr ident e (.inl rfl)).mp ae)
  · intro hit
    exact no (((m.compare ne ao oe).mp (rb_shift_meet sym ae hit) e (.inl rfl)).mp hit)
  intro quiet
  exact no ((rb_shift_row sym m (one e quiet) oe).mp ((rb_shift_row sym m (one e quiet) ao).mp ae))

theorem rb_shift_aligned (ne : ¬ Origin Q e) (notEq : e≠o) (loc : rb_local Q e o)
    (h : Aligned Q e x) : Radial Q e x := by
  obtain ⟨z,r,row⟩ := h
  rcases r with rfl|miss
  · obtain ⟨_,pin⟩ := (rb_target ne loc (.inl rfl)).resolve_left notEq
    exact .inl (pin _ row).symm
  exact .inr fun ⟨w,ew,xw⟩ => miss ⟨w,ew,(row w).mpr xw⟩

theorem rb_shift_partner (ne : ¬ Origin Q e) (loc : rb_local Q e o)
    (r : Radial Q e x) : x=o ∨ ∃ M N, sc_pair Q M N ∧ M e x :=
  (rb_target ne loc r).imp id And.left

theorem rb_shift_quiet (ne : ¬ Origin Q e) (notEq : e≠o) (loc : rb_local Q e o) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f := by
  have re : Radial Q e e := .inl rfl
  rcases loc e e re re with eq|eq|⟨_,_,_,_,S,_,_,_,_,_,w,hit,ret⟩
  · exact (notEq eq).elim
  · exact (notEq eq).elim
  obtain ⟨_,r,_⟩ := rb_trace w
  exact sx_live ne ⟨S,sc_layer r,hit,fun x sx => ⟨_,ret x sx,fun _ => Iff.rfl⟩⟩

theorem rb_shift_lost (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) :
    ¬ ∀ a, Radial Q e a → ∃ M N, sc_pair Q M N ∧ M e a := by
  intro all
  have ne := rb_shift_live sym sh
  obtain ⟨neq,_,active⟩ := rb_shift_off sym no sh
  obtain ⟨f,_,quiet⟩ := rb_shift_quiet ne neq loc
  obtain ⟨y,D,d,fy,ey,u,a,ue,ra,same⟩ := turn f
  obtain ⟨M,N,m,mey⟩ := all y (rb_shift_aligned ne neq loc ey)
  obtain ⟨v,uv⟩ := m.1.1 u
  have qu : sx_quiet Q e u := by
    intro t rt ut
    obtain ⟨s,rs,vs⟩ := (rb_contact_move (e:=e) sym m uv).mp ⟨t,rt,ut⟩
    obtain ⟨w,sw⟩ := d.1 s
    obtain ⟨k,ek,wk⟩ := (d.2.2 sw ue M N m).mp ⟨v,uv,sym _ _ vs⟩
    have wy := sym _ _ ((sc_row m ek mey w).mp (sym _ _ wk))
    obtain ⟨j,fj,sj⟩ := (d.2.2 sw fy Eq Eq (sc_refl Q)).mpr ⟨y,rfl,wy⟩
    exact quiet s rs (sym _ _ (fj.symm ▸ sj))
  obtain ⟨H,J,p,ea⟩ := all a ra
  apply active
  intro t rt et
  obtain ⟨b,rb,ab⟩ := (rb_contact_move (e:=e) sym p ea).mp ⟨t,rt,et⟩
  exact qu b rb ((same b rb).mpr ab)

theorem rb_shift_exception (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) :
    Radial Q e o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o := by
  have ne := rb_shift_live sym sh
  have lost := rb_shift_lost sym no sh loc turn
  constructor
  · right
    intro shared
    apply lost
    intro x rx
    exact (rb_shift_partner ne loc rx).resolve_left fun eq =>
      (rx.resolve_left (fun h => (rb_shift_off sym no sh).1 (h.trans eq))) (eq.symm ▸ shared)
  intro po
  apply lost
  intro x rx
  exact (rb_shift_partner ne loc rx).elim (fun eq => eq.symm ▸ po) id

#print axioms rb_shift_off
#print axioms rb_shift_aligned
#print axioms rb_shift_partner
#print axioms rb_shift_quiet
#print axioms rb_shift_lost
#print axioms rb_shift_exception
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
