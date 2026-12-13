import NativeCellDual

/-! Four comparisons force row associativity. Freeze the middle point and replace each outer point by one silent in a second direction. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable {T : X → X → X → Prop} {d : X}

def OrderedAt (Q : X → X → Prop) (T : X → X → X → Prop) (k x y z : X) :=
  ∀ {a b u v}, T x y a → T y z b → T a z u → T x b v → Same Q k u v

theorem ordered_left (h : ProbeSum Q T) (ho : Origin Q o) (nk : ¬ Origin Q k)
    (s : Same Q k x o) (y z : X) : OrderedAt Q T k x y z := by
  intro a b u v l r m n
  have ay := h.compatible nk s ident l (h.zero ho y).1
  exact link (h.compatible nk ay ident m r) (flip (h.compatible nk s ident n (h.zero ho b).1))

theorem ordered_right (h : ProbeSum Q T) (ho : Origin Q o) (nk : ¬ Origin Q k)
    (s : Same Q k z o) (x y : X) : OrderedAt Q T k x y z := by
  intro a b u v l r m n
  have by' := h.compatible nk ident s r (h.zero ho y).2
  exact link (h.compatible nk ident s m (h.zero ho a).2) (flip (h.compatible nk ident by' n l))

theorem ordered_cross (h : ProbeSum Q T) (nk : ¬ Origin Q k)
    (r : Same Q k x i) (s : Same Q k z j)
    (sep : Generation.Separates Q c d)
    (left : OrderedAt Q T c i y j) (right : OrderedAt Q T d i y j) :
    OrderedAt Q T k x y z := by
  intro a b u v l t m n
  obtain ⟨a',l'⟩ := h.total i y
  obtain ⟨b',t'⟩ := h.total y j
  obtain ⟨_,m'⟩ := h.total a' j
  obtain ⟨_,n'⟩ := h.total i b'
  have rows := sep (left l' t' m' n') (right l' t' m' n')
  exact link (h.compatible nk (h.compatible nk r ident l l') s m m')
    (link (fun w _ => rows w) (flip (h.compatible nk r (h.compatible nk ident s t t') n n')))

theorem four_assoc (four : Four Q) (ho : Origin Q o) (h : ProbeSum Q T)
    (l : T x y a) (r : T y z b) (m : T a z u) (n : T x b v) : SameRow Q u v := by
  obtain ⟨i,j,k,t,ni,nj,nk,nt,ij,kt,ik,it,jk,jt⟩ := four
  obtain ⟨c,xc,co⟩ := ij x o
  obtain ⟨d,zd,do'⟩ := kt z o
  have jc := ordered_left h ho nj co y
  have td (w : X) : OrderedAt Q T t w y d := ordered_right h ho nt do' w y
  have ixd : OrderedAt Q T i x y d := ordered_cross h ni xc ident jt (jc d) (td c)
  have kcz : OrderedAt Q T k c y z := ordered_cross h nk ident zd jt (jc d) (td c)
  have ixz : OrderedAt Q T i x y z := ordered_cross h ni xc ident jk (jc z) kcz
  have kxz : OrderedAt Q T k x y z := ordered_cross h nk ident zd it ixd (td x)
  exact ik (ixz l r m n) (kxz l r m n)

theorem four_comm (four : Four Q) (ho : Origin Q o) (h : ProbeSum Q T)
    (l : T x y a) (r : T y x b) : SameRow Q a b := by
  have rev : ProbeSum Q (fun x y z => T y x z) :=
    ⟨fun x y => h.total y x,fun hx y => ⟨(h.zero hx y).2,(h.zero hx y).1⟩,
     fun nk s t => h.compatible nk t s⟩
  exact Generation.sum_rows ⟨o,ho⟩ four h rev l r

#print axioms OrderedAt
#print axioms ordered_left
#print axioms ordered_right
#print axioms ordered_cross
#print axioms four_assoc
#print axioms four_comm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
