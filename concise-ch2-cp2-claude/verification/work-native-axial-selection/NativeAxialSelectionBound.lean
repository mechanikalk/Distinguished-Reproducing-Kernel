import NativeAxialSelectionRoots
import NativeAxialSelectionCross

/-! One short fibre detects membership in the centre of the recovered scalars. The global two-point bound recovers commutativity, and one genuine double suffices. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ShortMark (A : X → X → X → Prop) (Q : X → X → Prop) (e o x : X) :=
  ∃ y, Radial Q e y ∧ ∀ z, Radial Q e z → TwoMarks A e o x z → z=x ∨ z=y

def DoubleMark (A : X → X → X → Prop) (Q : X → X → Prop) (e o : X) :=
  ∃ x y, Radial Q e x ∧ Radial Q e y ∧ x≠y ∧ TwoMarks A e o x y ∧ ShortMark A Q e o x

def RayBound (A : X → X → X → Prop) (Q : X → X → Prop) (e o : X) :=
  ∀ x, Radial Q e x → ShortMark A Q e o x

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
include h vA

theorem short_centre (s : CrossLabels A Q e f) (rx : Radial Q e x) :
    ShortMark A Q e o x ↔ ScalarCentre Q e f x := by
  have p := h.spine
  constructor
  · rintro ⟨y,ry,k⟩
    apply short_orbit_centre p (norms_central p (cross_norms h vA s)) ry
    intro u a
    have ru : Radial Q e u := by
      obtain ⟨_,_,_,_,_,ax,_⟩ := a
      exact ax.radial
    exact k _ ru ((marks_iff h vA rx ru).mpr a)
  intro c
  obtain ⟨y,b⟩ := adjoint_exists p rx
  refine ⟨y,b.1,fun z rz a => ?_⟩
  exact (central_roots p c ((marks_iff h vA rx rz).mp a)).imp Eq.symm
    (fun v => adjoint_unique p v b)

theorem marks_adjoint (c : Abelian Q e f) (rx : Radial Q e x) (ry : Radial Q e y) :
    TwoMarks A e o x y ↔ x=y ∨ Adjoint Q e f x y := by
  have p := h.spine
  refine (marks_iff h vA rx ry).trans ⟨central_roots p (fun m => c m),?_⟩
  rintro (rfl|a)
  · exact conjugate_polynomial p (fun _ _ _ m => c m) p.unit (p.unit_left rx) (p.unit_right rx)
  exact adjoint_polynomial p (fun _ _ _ m => c m) a

theorem double_abelian (s : CrossLabels A Q e f) (d : DoubleMark A Q e o) :
    Abelian Q e f := by
  obtain ⟨x,y,rx,ry,n,k,w⟩ := d
  have p := h.spine
  have c : ScalarCentre Q e f x := fun t => (short_centre h vA s rx).mp w t
  have a := (central_roots p c ((marks_iff h vA rx ry).mp k)).resolve_left n
  exact fun {_ _ _} t => centre_abelian p (norms_central p (cross_norms h vA s)) a n c t

theorem bound_iff : CrossLabels A Q e f ∧ RayBound A Q e o ↔ Abelian Q e f := by
  constructor
  · rintro ⟨s,b⟩ x y z t
    have rx := (product_axes t).1
    exact (short_centre h vA s rx).mp (b x rx) t
  intro c
  have s : CrossLabels A Q e f := fun l r u => (cross_iff h vA).mpr ((symmetric_iff h vA).mpr (fun _ _ _ m => c m)) l r u
  exact ⟨s,fun _ r => (short_centre h vA s r).mpr (fun t => c t)⟩

theorem double_iff :
    CrossLabels A Q e f ∧ DoubleMark A Q e o ↔
      Abelian Q e f ∧ ∃ x y, Adjoint Q e f x y ∧ x≠y := by
  constructor
  · rintro ⟨s,d⟩
    have c : Abelian Q e f := fun t => double_abelian h vA s d t
    obtain ⟨_,_,rx,ry,n,k,_⟩ := d
    exact ⟨c,_,_,((marks_adjoint h vA c rx ry).mp k).resolve_left n,n⟩
  rintro ⟨c,x,y,a,n⟩
  obtain ⟨s,b⟩ := (bound_iff h vA).mpr c
  exact ⟨s,x,y,a.radial,a.1,n,(marks_adjoint h vA c a.radial a.1).mpr (.inr a),b x a.radial⟩

#print axioms ShortMark
#print axioms DoubleMark
#print axioms RayBound
#print axioms short_centre
#print axioms marks_adjoint
#print axioms double_abelian
#print axioms bound_iff
#print axioms double_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
