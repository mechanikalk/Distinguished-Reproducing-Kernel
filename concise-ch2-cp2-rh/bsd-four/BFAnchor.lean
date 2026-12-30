import BFShort
import BFExchange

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

/-- Read the actual line through the anchor, returning the class
    exchange, the point and which of the two distances is a square. -/
def BFAnchor (Q : X → X → Prop) (e o a n c W k : X) : Prop :=
  ∀ x y r, ZRational Q e o x → ZRational Q e o y → FibrePoint Q e o c x y →
    IntrinsicSum Q x n r → ¬ SameRow Q r o →
    ∃ z v t, ZRational Q e o z ∧ ZRational Q e o v ∧ FibrePoint Q e o c z v ∧
      BPMatch Q e o n x y z v ∧ IntrinsicSum Q z n t ∧ am_mul Q e o r t k ∧
      ¬ SameRow Q t o ∧ BFExchange Q e o a n c W x z ∧
      (BPSquare Q e o r ∨ BPSquare Q e o t) ∧ ¬ (BPSquare Q e o r ∧ BPSquare Q e o t)

theorem bf_anchor (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (Wpt : FibrePoint Q e o c W o)
    (ept : FibrePoint Q e o c e q) (npt : FibrePoint Q e o c n j)
    (bad : ¬ BPFromContact Q e o c W) (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o)
    (read : BSReading Q e o K L i p n q c W a) : BFAnchor Q e o a n c W k := by
  intro x y r rx ry pt xr nr
  have grp := an_group w
  have rn := zr_whole w (.inl prime.1)
  have rw := zr_neg w rn (an_swap w Wn)
  have ro := zr_whole w (.inl (rc_null am_refl))
  have rs := zr_neg w (zr_add w (zr_whole w (.inl (count_one w))) rn en) qs
  obtain ⟨na,_,eqv,law,_⟩ := read
  obtain ⟨m,Z,t,rm,_,last,other,Zt,rT⟩ := bp_anchor w kc lc hi hp pn two en curve nn qj
    Wn rx ry pt xr nr
  have first : BPLineAt Q e o n m o W o := ⟨o,o,Wn,am_zero_right w (zr_axis w rm),
    (grp.reversible.toProbeSum.zero (ra_origin w) o).2⟩
  have ne : ¬ SameRow Q W x := fun eq =>
    nr (grp.single xr ((ag_rows w eq am_refl am_refl).mp Wn))
  obtain ⟨z,rz,third,line⟩ := law W o x y m o rw ro Wpt rx ry pt rm ro first last (.inl ne)
  have zt := (ag_rows w (bp_third_unique w other third) am_refl am_refl).mp Zt
  obtain ⟨v,rv,onLine,onZ⟩ := third.2.2.1
  have nk := aq_live w qj (count_prime_three w two (an_swap w en)).2.1
    (aq_live w nn prime.2.1 prime.2.1)
  have nt := fun eq => nk ((am_zero w rT).mpr (.inr eq))
  have diff := (bp_separate w two (an_swap w en) nn qj rT (zr_add w rx rn xr)).1
  have xz : ¬ SameRow Q x z := fun eq =>
    diff (grp.single ((ag_rows w eq am_refl am_refl).mp xr) zt)
  exact ⟨z,v,t,rz,rv,onZ,⟨xz,m,last,onLine⟩,zt,rT,nt,
    bf_exchange w aa rs na eqv law two en nn Wn Wpt ept npt bad rx rz line,
    bf_distance w kc lc hi hp pn two prime en curve nn qn qj Wn rx ry pt xr nr rz zt rm third rT⟩

#print axioms BFAnchor
#print axioms bf_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
