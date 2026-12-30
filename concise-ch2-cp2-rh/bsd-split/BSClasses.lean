import BSPoint
import BSMeet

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

theorem bs_pair (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (rz : ZRational Q e o z)
    (point : BSPoint Q e o K L i p c a) (rV : ZRational Q e o V) (pt : FibrePoint Q e o c z V)
    (xX : BSFactor Q e a x U) (yY : BSFactor Q e a y Y) (zZ : BSFactor Q e a z Z)
    (xy : am_mul Q e o U Y l) (lz : am_mul Q e o l Z R) (sq : BSSquare Q e o a R) :
    BSAgree Q e o a x y ↔ BPFromContact Q e o c z := by
  have ra := ad_axis w aa
  have nx := ((bs_factors w ra na rx).2 _ xX).2.1
  have ny := ((bs_factors w ra na ry).2 _ yY).2.1
  obtain ⟨hz,nz,contact,_⟩ := (point z V rz rV pt).2 Z zZ
  have zl := aq_comm w lz (bs_axis w ra hz)
  refine (bs_agree w ra na rx ry xX yY xy).trans (Iff.trans ?_ contact.symm)
  exact ⟨fun pair => (bs_strip w aa rs na (aq_live w xy nx ny) pair lz).mp sq,
    fun square => (bs_strip w aa rs na nz square zl).mp sq⟩

/-- Read each pair on one line. Each comparison is equivalent to the
    opposite abscissa arising from rational contact. -/
def BSLine (Q : X → X → Prop) (e o a q c m d x y z : X) : Prop :=
  (∃ X' Y Z l R W, BSFactor Q e a x X' ∧ BSFactor Q e a y Y ∧ BSFactor Q e a z Z ∧
    am_mul Q e o X' Y l ∧ am_mul Q e o l Z R ∧ BSIntercept Q e o a q m d W ∧
    BSRow Q e o a W ∧ am_mul Q e o W W R ∧ ¬ SameRow Q W o) ∧
  (BSAgree Q e o a x y ↔ BPFromContact Q e o c z) ∧
  (BSAgree Q e o a x z ↔ BPFromContact Q e o c y) ∧
  (BSAgree Q e o a y z ↔ BPFromContact Q e o c x)

theorem bs_cycle (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (point : BSPoint Q e o K L i p c a)
    (rx : ZRational Q e o x) (rU : ZRational Q e o U) (pt : FibrePoint Q e o c x U)
    (ry : ZRational Q e o y) (rV : ZRational Q e o V) (other : FibrePoint Q e o c y V)
    (rz : ZRational Q e o z) (third : BPThird Q e o n c m d x y z)
    {X' : X}
    (xX : BSFactor Q e a x X') (yY : BSFactor Q e a y Y) (zZ : BSFactor Q e a z Z)
    (xy : am_mul Q e o X' Y l) (lz : am_mul Q e o l Z R)
    (line : BSIntercept Q e o a q m d W) (hw : BSRow Q e o a W)
    (ww : am_mul Q e o W W R) : BSLine Q e o a q c m d x y z := by
  have ra := ad_axis w aa
  obtain ⟨_,nx,_⟩ := (bs_factors w ra na rx).2 _ xX
  obtain ⟨hy,ny,_⟩ := (bs_factors w ra na ry).2 _ yY
  obtain ⟨hz,nz,_⟩ := (bs_factors w ra na rz).2 _ zZ
  have live := aq_live w lz (aq_live w xy nx ny) nz
  have nw := fun wo => live ((am_zero w ww).mpr (.inl wo))
  obtain ⟨v,rv,_,onZ⟩ := third.2.2.1
  have sq : BSSquare Q e o a R := ⟨W,hw,ww⟩
  have aY := bs_axis w ra hy
  have aZ := bs_axis w ra hz
  have aX := ad_axis w xy
  obtain ⟨j,xz,_⟩ := am_total w aX Z
  obtain ⟨k,yz,_⟩ := am_total w aY Z
  have zx := aq_comm w xz aZ
  have zy := aq_comm w yz aZ
  have zl := aq_comm w lz aZ
  have jy := am_compose w zx xy zl
  have kx := am_compose w zy (aq_comm w xy aY) zl
  exact ⟨⟨X',Y,Z,l,R,W,xX,yY,zZ,xy,lz,line,hw,ww,nw⟩,
    bs_pair w aa rs na rx ry rz point rv onZ xX yY zZ xy lz sq,
    bs_pair w aa rs na rx rz ry point rV other xX zZ yY xz jy sq,
    bs_pair w aa rs na ry rz rx point rU pt yY zZ xX yz kx sq⟩

#print axioms bs_pair
#print axioms BSLine
#print axioms bs_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
