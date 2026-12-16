import ReturnRigidWalk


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

/-- Loop successors exist at every step. Choose a loop in the
    penultimate layer to bound its whole quiet region. -/
theorem rr_last (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) :
    ∃ y, Q y y ∧ ∀ x, sx_quiet Q y x → x=e ∨ x=o := by
  obtain ⟨D,f,d,ef,q⟩ := rr_start h neq fixed ee
  have ff := (d.edge ef ef).mp ee
  have go (x : X) (xx : Q x x) : ∃ z, Q z z ∧ sx_quiet Q x z := by
    obtain ⟨T,t,ex⟩ := rr_orbit h neq fixed ee xx
    obtain ⟨z,fz⟩ := t.left f
    exact ⟨z,(t.edge fz fz).mp ff,rr_quiet t ex fz q⟩
  obtain ⟨S,r,_,bound⟩ := rr_layer h neq fixed ee
  have k := r (fun A => (∃ x, Q x x ∧ A x) ∧
    ∃ y, Q y y ∧ ∀ z, sx_quiet Q y z → A z)
    ⟨go e ee,e,ee,fun _ hz => hz⟩ (by
      rintro A ⟨⟨x,xx,ax⟩,_⟩
      have step (z : X) (xz : sx_quiet Q x z) : sx_next Q A z :=
        ⟨x,fun n => n _ xx,ax,xz⟩
      obtain ⟨z,zz,xz⟩ := go x xx
      exact ⟨⟨z,zz,step z xz⟩,x,xx,step⟩)
  obtain ⟨y,yy,endp⟩ := k.2
  exact ⟨y,yy,fun x qx => bound _ (endp x qx)⟩

theorem rr_row_copy (d : Bridge Q Q D) (xu : D x u) (yv : D y v)
    (r : SameRow Q x y) : SameRow Q u v := by
  intro t
  obtain ⟨z,zt⟩ := d.right t
  exact (d.edge xu zt).symm.trans ((r z).trans (d.edge yv zt))

/-- When o has no loop, the two quiet rows are distinct. -/
theorem rr_quiet_pair (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (no : ¬ Q o o) :
    ∃ f, Q f f ∧ sx_quiet Q e f ∧ ∀ z, sx_quiet Q e z → SameRow Q f z ∨ z=o := by
  obtain ⟨_,f,t,ef,q⟩ := rr_start h neq fixed ee
  have ff := (t.edge ef ef).mp ee
  have a := rr_axis h neq fixed ee
  have qo : sx_quiet Q e o := by
    intro b rb
    rcases a.2.1 b rb with p|p
    · subst b
      exact fun hit => a.1 ⟨e,ee,hit⟩
    subst b
    exact no
  obtain ⟨y,yy,endp⟩ := rr_last h neq fixed ee
  obtain ⟨D,d,ey⟩ := rr_orbit h neq fixed ee yy
  obtain ⟨b,fb⟩ := d.left f
  obtain ⟨c,oc⟩ := d.left o
  have be := (endp b (rr_quiet d ey fb q)).resolve_right fun eq =>
    no (eq ▸ (d.edge fb fb).mp ff)
  have co := (endp c (rr_quiet d ey oc qo)).resolve_left fun eq =>
    no ((d.edge oc oc).mpr (eq.symm ▸ ee))
  subst b
  subst c
  refine ⟨f,ff,q,?_⟩
  intro z qz
  obtain ⟨w,zw⟩ := d.left z
  rcases endp w (rr_quiet d ey zw qz) with p|p
  · subst w
    exact .inl (d.flip.same_row fb zw)
  subst w
  exact .inr (rr_pin h neq fixed ee (.inr a.1) (d.flip.same_row oc zw))

#print axioms rr_last
#print axioms rr_row_copy
#print axioms rr_quiet_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
