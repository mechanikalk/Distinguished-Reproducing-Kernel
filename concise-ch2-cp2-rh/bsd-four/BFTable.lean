import BFCover

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Test the two classes exchanged by the rational vertical zero.
    Neither sign, nor any trace or square reading, enters this test. -/
def BFEven (Q : X → X → Prop) (e o n c W x y : X) : Prop :=
  BPFromContact Q e o c x ∨ BSRelated Q e o n c x y W o

/-- All four intersections of two independent tests. -/
def BFTable (Q : X → X → Prop) (e o a n c W x y T : X) : Prop :=
  (BPFromContact Q e o c x ↔ BPSquare Q e o T ∧ BFEven Q e o n c W x y) ∧
  (BSAgree Q e o a x n ↔ BPSquare Q e o T ∧ ¬ BFEven Q e o n c W x y) ∧
  (BSAgree Q e o a x W ↔ ¬ BPSquare Q e o T ∧ BFEven Q e o n c W x y) ∧
  (BSAgree Q e o a x e ↔ ¬ BPSquare Q e o T ∧ ¬ BFEven Q e o n c W x y)

theorem bf_table (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (Wn : IntrinsicSum Q W n o)
    (Wpt : FibrePoint Q e o c W o) (ept : FibrePoint Q e o c e q) (npt : FibrePoint Q e o c n j)
    (badW : ¬ BPFromContact Q e o c W) (badE : ¬ BPFromContact Q e o c e)
    (badN : ¬ BPFromContact Q e o c n)
    (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o)
    (read : BSReading Q e o K L i p n q c W a)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c x y)
    (cover : BFCover Q e o a n c W x T) : BFTable Q e o a n c W x y T := by
  have re := zr_whole w (.inl (count_one w))
  have rn := zr_add w re re two
  have rw := zr_neg w rn (an_swap w Wn)
  have ro := zr_whole w (.inl (rc_null am_refl))
  have rq := zr_add w re rn en
  have rj := zr_mul w rn rn nn
  obtain ⟨na,points,eqv,_,⟨en',ew,nw,_⟩,law⟩ := read
  have rel := law x y W o rx ry pt rw ro Wpt
  have hit := fun (src : BPFromContact Q e o c x) {z v} (rz : ZRational Q e o z) (rv : ZRational Q e o v)
      (onZ : FibrePoint Q e o c z v) => bs_neutral w aa (zr_neg w rq qs) na points rx ry pt src rz rv onZ
  have ce := fun src same => badE ((hit src re rq ept).mp same)
  have cn := fun src same => badN ((hit src rn rj npt).mp same)
  have cw := fun src same => badW ((hit src rw ro Wpt).mp same)
  have ex := fun same => eqv.2.1 x e rx re same
  have nx := fun same => eqv.2.1 x n rx rn same
  have notN : BSAgree Q e o a x n → ¬ BFEven Q e o n c W x y := by
    rintro same (src|geometric)
    · exact cn src same
    exact nw (eqv.2.2 n x W rn rx rw (nx same) (rel.mpr geometric))
  have notE : BSAgree Q e o a x e → ¬ BFEven Q e o n c W x y := by
    rintro same (src|geometric)
    · exact ce src same
    exact ew (eqv.2.2 e x W re rx rw (ex same) (rel.mpr geometric))
  have diff := fun xe xn => en' (eqv.2.2 e x n re rx rn (ex xe) xn)
  rcases cover with ⟨sq,src|xn⟩|⟨ns,xw|xe⟩
  · have pos : BFEven Q e o n c W x y := .inl src
    exact ⟨⟨fun _ => ⟨sq,pos⟩,fun _ => src⟩,
      ⟨fun n' => (cn src n').elim,fun h => (h.2 pos).elim⟩,
      ⟨fun w' => (cw src w').elim,fun h => (h.1 sq).elim⟩,
      ⟨fun e' => (ce src e').elim,fun h => (h.1 sq).elim⟩⟩
  · exact ⟨⟨fun c' => (cn c' xn).elim,fun h => (notN xn h.2).elim⟩,
      ⟨fun _ => ⟨sq,notN xn⟩,fun _ => xn⟩,
      ⟨fun w' => (notN xn (.inr (rel.mp w'))).elim,fun h => (h.1 sq).elim⟩,
      ⟨fun e' => (diff e' xn).elim,fun h => (h.1 sq).elim⟩⟩
  · have pos : BFEven Q e o n c W x y := .inr (rel.mp xw)
    exact ⟨⟨fun c' => (cw c' xw).elim,fun h => (ns h.1).elim⟩,
      ⟨fun n' => (notN n' pos).elim,fun h => (ns h.1).elim⟩,
      ⟨fun _ => ⟨ns,pos⟩,fun _ => xw⟩,
      ⟨fun e' => (notE e' pos).elim,fun h => (h.2 pos).elim⟩⟩
  exact ⟨⟨fun c' => (ce c' xe).elim,fun h => (ns h.1).elim⟩,
    ⟨fun n' => (diff xe n').elim,fun h => (ns h.1).elim⟩,
    ⟨fun w' => (notE xe (.inr (rel.mp w'))).elim,fun h => (notE xe h.2).elim⟩,
    ⟨fun _ => ⟨ns,notE xe⟩,fun _ => xe⟩⟩

#print axioms BFEven
#print axioms BFTable
#print axioms bf_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
