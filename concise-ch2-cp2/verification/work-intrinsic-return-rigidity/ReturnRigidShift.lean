import ReturnRigidLast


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

/-- The two quiet rows bound the number of rows meeting e.
    The image of the quiet loop f meets both f and e. -/
theorem rr_two (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (no : ¬ Q o o) :
    ∃ f t, Q f f ∧ ¬ Q f e ∧ Q t e ∧ Q t f ∧
      ∀ z, Q z e → SameRow Q t z ∨ z=e := by
  obtain ⟨f,ff,q,bound⟩ := rr_quiet_pair h neq fixed ee no
  obtain ⟨miss,axis,_⟩ := rr_axis h neq fixed ee
  have ne := rb_shift_live h.1 h.2.1
  have qo : sx_quiet Q e o := by
    intro b rb
    rcases axis b rb with p|p
    · subst b
      exact fun hit => miss ⟨e,ee,hit⟩
    subst b
    exact no
  obtain ⟨M,_,m,_,_,oe,one⟩ := h.2.1
  obtain ⟨t,ft⟩ := m.total f
  have same : Same Q e o f :=
    fun x rx => ⟨fun v => (qo x rx v).elim,fun v => (q x rx v).elim⟩
  have te := ((m.compare ne oe ft).mp same e (.inl rfl)).mp ee
  have tf := (rb_shift_row h.1 m (one f q) ft).mp ff
  refine ⟨f,t,ff,q e (.inl rfl),te,tf,?_⟩
  intro z ze
  obtain ⟨u,uz⟩ := m.onto z
  have ou := (m.compare ne oe uz).mpr (rb_shift_meet h.1 ee ze)
  have qu : sx_quiet Q e u := fun a ra hit => qo a ra ((ou a ra).mpr hit)
  rcases bound u qu with row|eq
  · exact .inl (dc_parallel_row h.1 m ft uz row)
  subst u
  exact .inr (rr_pin h neq fixed ee (.inl rfl) (dc_parallel_row h.1 m oe uz (fun _ => Iff.rfl)))

/-- Three different rows cannot all meet a loop. -/
theorem rr_three (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (no : ¬ Q o o) (xx : Q x x) (ax : Q a x) (bx : Q b x) (cx : Q c x) :
    SameRow Q a b ∨ SameRow Q a c ∨ SameRow Q b c := by
  obtain ⟨_,_,_,_,_,_,bound⟩ := rr_two h neq fixed ee no
  obtain ⟨_,d,ex⟩ := rr_orbit h neq fixed ee xx
  obtain ⟨i,ia⟩ := d.right a
  obtain ⟨j,jb⟩ := d.right b
  obtain ⟨k,kc⟩ := d.right c
  rcases bound i ((d.edge ia ex).mpr ax) with r|r <;>
    rcases bound j ((d.edge jb ex).mpr bx) with s|s
  · exact .inl (rr_row_copy d ia jb (fun u => (r u).symm.trans (s u)))
  · rcases bound k ((d.edge kc ex).mpr cx) with w|w
    · exact .inr (.inl (rr_row_copy d ia kc (fun u => (r u).symm.trans (w u))))
    subst j
    subst k
    exact .inr (.inr (d.same_row jb kc))
  · rcases bound k ((d.edge kc ex).mpr cx) with w|w
    · exact .inr (.inr (rr_row_copy d jb kc (fun u => (s u).symm.trans (w u))))
    subst i
    subst k
    exact .inr (.inl (d.same_row ia kc))
  subst i
  subst j
  exact .inl (d.same_row ia jb)

#print axioms rr_two
#print axioms rr_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
