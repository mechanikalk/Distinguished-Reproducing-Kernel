import ReturnNormAxisFixed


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

variable {A : (X → X → Prop) → (X → X → Prop) → Prop} {S : X → Prop}
variable {T P R : X → X → Prop}

/-- Propagate a single seed comparison along the walk. -/
theorem nr_axis_lift (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (left : ∀ x, ∃ y, D x y) (right : ∀ y, ∃ x, D x y)
    (rgt : ∀ y, ∃ x, T x y)
    (d : ∀ {x y u v}, D x u → T y v → (Q x y ↔ Q u v))
    (lift : ∀ {U V : X → X → Prop}, sc_pair Q U V →
      sc_pair Q (ir_push (Reverse D) U) (ir_push (Reverse T) V))
    (cross : nr_axis_cross Q A D T)
    (sel : A M N) (m : sc_pair Q M N) (ex : D e x)
    (w : ge_walk Q e M S a) :
    ∃ b u, rb_walk Q e x M S a b ∧ D a u ∧ SameRow Q b u := by
  have step {i j v z} (ij : M i j) (iv : D i v) (vz : M v z) :
      ∃ u, D j u ∧ SameRow Q z u := by
    obtain ⟨h,hz⟩ := right z
    obtain ⟨u,ju⟩ := left j
    have row := nr_axis_seed sym neq shift test d rgt cross sel m (lift m)
      ij (show ir_push (Reverse D) M i h from ⟨v,z,iv,hz,vz⟩)
    refine ⟨u,ju,?_⟩
    intro t
    obtain ⟨l,lt⟩ := rgt t
    exact (d hz lt).symm.trans ((row l).symm.trans (d ju lt))
  apply w (fun B y => ∃ b u, rb_walk Q e x M B y b ∧ D y u ∧ SameRow Q b u)
  · intro y ey
    obtain ⟨b,xb⟩ := m.1.1 x
    obtain ⟨u,yu,bu⟩ := step ey ex xb
    exact ⟨b,u,fun _ start _ => start _ _ ey xb,yu,bu⟩
  rintro B i j ⟨b,v,run,iv,bv⟩ ij
  obtain ⟨z,vz⟩ := m.1.1 v
  obtain ⟨c,bc⟩ := m.1.1 b
  obtain ⟨u,ju,zu⟩ := step ij iv vz
  have cz := (ge_rows m bc vz).mp bv
  exact ⟨c,u,fun P start next => next _ _ _ _ _ (run P start next) ij bc,
    ju,fun t => (cz t).trans (zu t)⟩

/-- Comparisons against the chosen seeds imply the anchored comparison
    against every paired action, including ones never chosen. -/
theorem nr_axis_all (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (shift : ge_shift Q e o) (test : nr_axis_test Q e o A)
    (left : ∀ x, ∃ y, D x y) (right : ∀ y, ∃ x, D x y)
    (lft : ∀ x, ∃ y, T x y) (rgt : ∀ y, ∃ x, T x y)
    (d : ∀ {x y u v}, D x u → T y v → (Q x y ↔ Q u v))
    (lift : ∀ {U V : X → X → Prop}, sc_pair Q U V →
      sc_pair Q (ir_push (Reverse D) U) (ir_push (Reverse T) V))
    (cross : nr_axis_cross Q A D T) : ge_cross Q e D T := by
  obtain ⟨axes,pin,out,quiet⟩ := nr_axis_basic sym neq shift test
  have sh := ((ge_shift_iff sym).mp shift).1
  obtain ⟨_,i,_,_,ie,_⟩ := id sh
  have ei := sym _ _ ie
  intro P R p
  obtain ⟨a,ea⟩ := p.1.1 e
  rcases test a (pin a (p.1.aligned ea)) with eq|⟨M,N,S,sel,m,_,w,_⟩
  · subst a
    apply False.elim
    apply ge_contact_active sym sh
    intro b rb eb
    obtain ⟨t,rt,ot⟩ := (rb_contact_move sym p ea).mp ⟨b,rb,eb⟩
    exact quiet t rt ot
  obtain ⟨x,ex⟩ := left e
  obtain ⟨b,u,run,au,bu⟩ := nr_axis_lift sym neq shift test left right rgt d lift cross sel m ex w
  obtain ⟨_,wd,ea',xb⟩ := rb_trace run
  obtain ⟨z,xz⟩ := p.1.1 x
  have zb := ge_determined sym axes pin out p (sc_pair_run wd m) ea ea'
    (fun _ => Iff.rfl) xz xb
  obtain ⟨j,ij⟩ := lft i
  obtain ⟨t,jt⟩ := p.2.1.1 j
  exact ⟨i,a,u,j,t,ei,ea,au,ij,jt,(bu t).mp ((zb t).mp ((p.2.2 xz jt).mp ((d ex ij).mp ei)))⟩

#print axioms nr_axis_lift
#print axioms nr_axis_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
