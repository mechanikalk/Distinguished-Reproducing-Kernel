import ReturnOrbitSignSum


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
variable {x' y' z' w' u' v' : X}

/-- Symmetrization is internal to the recovered projective pairing. -/
def ro_sign_trace (Q : X → X → Prop) (e f x y a : X) : Prop :=
  ∃ u v, Projective.pairing Q e x y u ∧ Projective.pairing Q e y x v ∧ Plus Q e f u v a

theorem ro_sign_tr_full (p : Spine Q e f o) (x y : X) :
    ∃ a, ro_sign_trace Q e f x y a := by
  obtain ⟨_,rx,l,_⟩ := pair_value p x y
  obtain ⟨_,ry,r,_⟩ := pair_value p y x
  obtain ⟨_,g⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rx ry
  exact ⟨_,_,_,l,r,g⟩

theorem ro_sign_tr_unique (p : Spine Q e f o)
    (l : ro_sign_trace Q e f x y a) (r : ro_sign_trace Q e f x y b) : a=b := by
  obtain ⟨_,_,i,j,g⟩ := l
  obtain ⟨_,_,k,m,h⟩ := r
  obtain rfl := pair_unique p i k
  obtain rfl := pair_unique p j m
  exact p.incidence.single p.moves g h

theorem ro_sign_tr_flip (p : Spine Q e f o)
    (l : ro_sign_trace Q e f x y a) : ro_sign_trace Q e f y x a := by
  obtain ⟨_,_,i,j,g⟩ := l
  exact ⟨_,_,j,i,(Seed.moves p.incidence p.moves).commute p.origin g⟩

theorem ro_sign_tr_axis (l : ro_sign_trace Q e f x y a) : Radial Q e a := by
  obtain ⟨_,_,_,_,s⟩ := l
  exact s.1

theorem ro_sign_tr_keep (p : Spine Q e f o)
    (l : ro_sign_trace Q e f x y a)
    (h : SameProbes Q x y u v ∨ SameProbes Q x y v u) : ro_sign_trace Q e f u v a := by
  have push {i j : X} (g : SameProbes Q x y i j) : ro_sign_trace Q e f i j a := by
    obtain ⟨_,_,r,s,t⟩ := l
    obtain ⟨_,_,ij,_⟩ := pair_value p i j
    obtain ⟨_,_,ji,_⟩ := pair_value p j i
    obtain rfl := (probe_equal p r ij).mp g
    obtain rfl := (probe_equal p s ji).mp (ro_sign_flip p g)
    exact ⟨_,_,ij,ji,t⟩
  exact h.elim push (fun g => ro_sign_tr_flip p (push g))

theorem ro_sign_tr_add (p : Spine Q e f o)
    (s : IntrinsicSum Q x y z)
    (l : ro_sign_trace Q e f x w a) (r : ro_sign_trace Q e f y w b)
    (t : Plus Q e f a b c) : ro_sign_trace Q e f z w c := by
  obtain ⟨_,_,i,j,g⟩ := l
  obtain ⟨_,_,k,m,h⟩ := r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,u⟩ := op.sum_exists p.origin i.1 k.1
  obtain ⟨_,v⟩ := op.sum_exists p.origin j.1 m.1
  exact ⟨_,_,add_first p s i k u,add_second p s j m v,p.plus_medial u v g h t⟩

theorem ro_sign_tr_cancel (p : Spine Q e f o)
    (s : IntrinsicSum Q x y z)
    (l : ro_sign_trace Q e f x w a) (r : ro_sign_trace Q e f z w a) :
    ro_sign_trace Q e f y w o := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,k⟩ := ro_sign_tr_full p y w
  obtain ⟨_,u⟩ := op.sum_exists p.origin (ro_sign_tr_axis l) (ro_sign_tr_axis k)
  obtain rfl := ro_sign_tr_unique p (ro_sign_tr_add p s l k u) r
  exact op.cancel p.origin u (op.plus_zero (ro_sign_tr_axis l) p.origin) ▸ k

theorem ro_sign_tr_zero (p : Spine Q e f o) (s : ro_sign_trace Q e f x x o) :
    x=o := by
  obtain ⟨a,_,l,r,t⟩ := s
  obtain rfl := pair_unique p l r
  have eq := p.pin (p.double_zero (z:=a)
    ⟨o,p.origin,t⟩)
  exact p.pin (diagonal_null p (eq ▸ l))

#print axioms ro_sign_trace
#print axioms ro_sign_tr_full
#print axioms ro_sign_tr_unique
#print axioms ro_sign_tr_flip
#print axioms ro_sign_tr_axis
#print axioms ro_sign_tr_keep
#print axioms ro_sign_tr_add
#print axioms ro_sign_tr_cancel
#print axioms ro_sign_tr_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

