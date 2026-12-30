import BFTransfer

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

/-- Compare with one orientation of the original line of slope one.
    Its residual abscissa is fixed by the sum, even if the row used
    by the intersection proof is a different representative. -/
theorem bf_reference (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (eqv : BSEquivalence Q e o a) (law : BSChords Q e o a n q c)
    (Wn : IntrinsicSum Q W n o) (rW : ZRational Q e o W) (Wpt : FibrePoint Q e o c W o)
    (rx : ZRational Q e o x) (rz : ZRational Q e o z) (line : BSLine Q e o a q c m d W x z)
    (ry : ZRational Q e o y) (rU : ZRational Q e o U) (pt : FibrePoint Q e o c y U)
    (yn : IntrinsicSum Q y n U) (nU : ¬ SameRow Q U o)
    (rv : ZRational Q e o v) (Wy : IntrinsicSum Q W y l) (lv : IntrinsicSum Q l v e) :
    BSAgree Q e o a x y ↔ BSAgree Q e o a z v := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ro := zr_whole w (.inl (rc_null am_refl))
  have re := zr_whole w (.inl (count_one w))
  have first : BPLineAt Q e o n e o W o := ⟨o,o,Wn,am_one_left,(zero o).2⟩
  have last : BPLineAt Q e o n e o y U := ⟨U,U,yn,am_one_left,(zero U).2⟩
  have ne : ¬ SameRow Q W y := fun eq =>
    nU (grp.single yn ((ag_rows w eq am_refl am_refl).mp Wn))
  obtain ⟨V,rV,third,ref⟩ := law W o y U e o rW ro Wpt ry rU pt re ro first last (.inl ne)
  obtain ⟨_,_,add,sum,mul⟩ := third.1
  have ve := grp.cancel ((ag_rows w (grp.single add Wy) am_refl am_refl).mp sum) lv
    (am_congr w mul am_one_left am_refl am_refl)
  refine (bf_transfer w aa rs na rW rx ry rz rV line ref).trans ?_
  exact ⟨fun yes => eqv.2.2 z V v rz rV rv yes (eqv.1 V v rV ve),
    fun yes => eqv.2.2 z v V rz rv rV yes (eqv.1 v V rv (am_rev ve))⟩

/-- On the original line the anchor exchanges the two live classes.
    On every other line through it exactly the same exchanges occur. -/
def BFExchange (Q : X → X → Prop) (e o a n c W x z : X) : Prop :=
  (BSAgree Q e o a x e ↔ BSAgree Q e o a z n) ∧
  (BSAgree Q e o a x n ↔ BSAgree Q e o a z e) ∧
  (BSAgree Q e o a x W ↔ BPFromContact Q e o c z) ∧
  (BSAgree Q e o a z W ↔ BPFromContact Q e o c x) ∧
  ¬ BSAgree Q e o a x z

theorem bf_exchange (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (rs : ZRational Q e o s) (na : ¬ ZRational Q e o a)
    (eqv : BSEquivalence Q e o a) (law : BSChords Q e o a n q c)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (Wn : IntrinsicSum Q W n o) (Wpt : FibrePoint Q e o c W o)
    (ept : FibrePoint Q e o c e q) (npt : FibrePoint Q e o c n j)
    (bad : ¬ BPFromContact Q e o c W) (rx : ZRational Q e o x) (rz : ZRational Q e o z)
    (line : BSLine Q e o a q c m d W x z) : BFExchange Q e o a n c W x z := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have re := zr_whole w (.inl (count_one w))
  have rn := zr_add w re re two
  have rw := zr_neg w rn (an_swap w Wn)
  have nq := (count_prime_three w two (an_swap w en)).2.1
  have nj := aq_live w nn (ri_two_live w two) (ri_two_live w two)
  obtain ⟨l,We⟩ := grp.reversible.toProbeSum.total W e
  have ln := bp_swap w Wn (zero e).1 We
  have left := bf_reference w aa rs na eqv law Wn rw Wpt rx rz line re (zr_add w re rn en)
    ept en nq rn We ln
  have right := bf_reference w aa rs na eqv law Wn rw Wpt rx rz line rn (zr_mul w rn rn nn)
    npt ((ri_double w two).mp nn) nj re Wn (zero e).1
  obtain ⟨_,wx,wz,xz⟩ := line
  exact ⟨left,right,
    ⟨fun same => wx.mp (eqv.2.1 x W rx rw same),fun hit => eqv.2.1 W x rw rx (wx.mpr hit)⟩,
    ⟨fun same => wz.mp (eqv.2.1 z W rz rw same),fun hit => eqv.2.1 W z rw rz (wz.mpr hit)⟩,
    fun same => bad (xz.mp same)⟩

#print axioms bf_reference
#print axioms BFExchange
#print axioms bf_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
