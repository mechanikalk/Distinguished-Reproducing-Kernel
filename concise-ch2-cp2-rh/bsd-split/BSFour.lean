import BSRelation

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

/-- The tangent residuals occupy one class. This claim compares
    points of either ordinate, including the rational vertical zero. -/
theorem bs_neutral (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (point : BSPoint Q e o K L i p c a)
    (rx : ZRational Q e o x) (rU : ZRational Q e o U) (pt : FibrePoint Q e o c x U)
    (hit : BPFromContact Q e o c x)
    (ry : ZRational Q e o y) (rV : ZRational Q e o V) (other : FibrePoint Q e o c y V) :
    BSAgree Q e o a x y ↔ BPFromContact Q e o c y := by
  obtain ⟨⟨r,xr⟩,first⟩ := point x U rx rU pt
  obtain ⟨⟨t,yt⟩,second⟩ := point y V ry rV other
  obtain ⟨hr,nr,sq,_⟩ := first r xr
  obtain ⟨l,rt,_⟩ := am_total w (bs_axis w (ad_axis w aa) hr) t
  exact (bs_agree w (ad_axis w aa) na rx ry xr yt rt).trans
    ((bs_strip w aa rs na nr (sq.mp hit) rt).trans (second t yt).2.2.1.symm)

/-- At least four distinct classes, without a quotient construction.
    The fourth has representatives outside any finite list, including
    when the list is tested on trace and abscissa simultaneously. -/
def BSFour (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p a n q c W : X) : Prop :=
  ¬ BSAgree Q e o a e n ∧ ¬ BSAgree Q e o a e W ∧ ¬ BSAgree Q e o a n W ∧
  ∀ (I : X → Prop) (H : (X → X → Prop) → X → Prop), IndexSum Q o I H →
    (∀ u, I u → ZRational Q e o u) →
    ∃ x y t, BPVisit Q e o n q c x y ∧ ZRational Q e o x ∧ ZRational Q e o y ∧
      FibrePoint Q e o c x y ∧ BPFromContact Q e o c x ∧ BPTrace Q e o K L i p x t ∧
      BPSquare Q e o t ∧ (∀ u, I u → ¬ SameRow Q x u ∧ ¬ SameRow Q t u) ∧
      ¬ BSAgree Q e o a x e ∧ ¬ BSAgree Q e o a x n ∧ ¬ BSAgree Q e o a x W ∧
      ∀ z v, ZRational Q e o z → ZRational Q e o v → FibrePoint Q e o c z v →
        (BSAgree Q e o a x z ↔ BPFromContact Q e o c z)

theorem bs_four (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (point : BSPoint Q e o K L i p c a) (eqv : BSEquivalence Q e o a)
    (law : BSChords Q e o a n q c) (inf : BPInfinite Q e o K L i p n q c)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (Wn : IntrinsicSum Q W n o)
    (Wpt : FibrePoint Q e o c W o) (ept : FibrePoint Q e o c e q)
    (npt : FibrePoint Q e o c n j) (badW : ¬ BPFromContact Q e o c W)
    (badE : ¬ BPFromContact Q e o c e) (badN : ¬ BPFromContact Q e o c n) :
    BSFour Q e o K L i p a n q c W := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ro := zr_whole w (.inl (rc_null am_refl))
  have re := zr_whole w (.inl (count_one w))
  have rn := zr_add w re re two
  have rq := zr_add w re rn en
  have rj := zr_mul w rn rn nn
  have rw := zr_neg w rn (an_swap w Wn)
  have first : BPLineAt Q e o n e o e q := ⟨q,q,en,am_one_left,(zero q).2⟩
  have last : BPLineAt Q e o n e o n j := ⟨j,j,(ri_double w two).mp nn,am_one_left,(zero j).2⟩
  have diff : ¬ SameRow Q e n := fun eq => am_one_live w (grp.cancel two (zero e).2 (am_rev eq))
  obtain ⟨z,rz,third,_,pair,ez,nz⟩ :=
    law e q n j e o re rq ept rn rj npt re ro first last (.inl diff)
  obtain ⟨_,_,el,lz,ee⟩ := third.1
  have qz := (ag_rows w (grp.single el en) am_refl (am_congr w ee am_one_left am_refl am_refl)).mp lz
  have eq := grp.cancel qz (defect_assoc w en (an_swap w Wn) (zero e).2) am_refl
  have wz := eqv.1 W z rw (am_rev eq)
  refine ⟨fun same => badW (bs_move_contact w (pair.mp same) eq),
    fun same => badN (ez.mp (eqv.2.2 e W z re rw rz same wz)),
    fun same => badE (nz.mp (eqv.2.2 n W z rn rw rz same wz)),?_⟩
  intro I H idx rat
  obtain ⟨x,y,t,visit,rx,ry,pt,src,tr,_,_,square,miss⟩ := inf.2 I H idx rat
  have common := fun {z v} (rz : ZRational Q e o z) (rv : ZRational Q e o v)
      (onZ : FibrePoint Q e o c z v) => bs_neutral w aa rs na point rx ry pt src rz rv onZ
  exact ⟨x,y,t,visit,rx,ry,pt,src,tr,square,miss,fun same => badE ((common re rq ept).mp same),
    fun same => badN ((common rn rj npt).mp same),fun same => badW ((common rw ro Wpt).mp same),
    fun _ _ => common⟩

#print axioms bs_neutral
#print axioms BSFour
#print axioms bs_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
