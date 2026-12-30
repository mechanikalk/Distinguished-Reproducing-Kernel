import BFPatterns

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

/-- Exactly four classes, with two independent tests. Every point
    has its trace and the comparison applies to all representatives. -/
def BFExact (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q c W j k a : X) : Prop :=
  BSReading Q e o K L i p n q c W a ∧ BFAnchor Q e o a n c W k ∧
  BFPatterns Q e o K L i p n q c W j ∧
  (∀ x y, ZRational Q e o x → ZRational Q e o y → FibrePoint Q e o c x y →
    (∃ T, BPTrace Q e o K L i p x T) ∧
    ∀ T, BPTrace Q e o K L i p x T → BFCover Q e o a n c W x T ∧ BFTable Q e o a n c W x y T) ∧
  ∀ x U y V T R, ZRational Q e o x → ZRational Q e o U → FibrePoint Q e o c x U →
    ZRational Q e o y → ZRational Q e o V → FibrePoint Q e o c y V →
    BPTrace Q e o K L i p x T → BPTrace Q e o K L i p y R →
    (BSAgree Q e o a x y ↔ BSRelated Q e o n c x U y V) ∧
    (BSRelated Q e o n c x U y V ↔ (BPSquare Q e o T ↔ BPSquare Q e o R) ∧
      (BFEven Q e o n c W x U ↔ BFEven Q e o n c W y V))

theorem bf_exact (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (Wpt : FibrePoint Q e o c W o)
    (ept : FibrePoint Q e o c e q) (npt : FibrePoint Q e o c n j)
    (bad : ¬ BPFromContact Q e o c W) (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o)
    (read : BSReading Q e o K L i p n q c W a)
    (badE : ¬ BPFromContact Q e o c e) (badN : ¬ BPFromContact Q e o c n) :
    BFExact Q e o K L i p n q c W j k a := by
  have anchor := bf_anchor w kc lc hi hp pn two prime en curve nn qn qj Wn Wpt ept npt bad aa qs read
  have rows : ∀ x y, ZRational Q e o x → ZRational Q e o y → FibrePoint Q e o c x y →
      (∃ T, BPTrace Q e o K L i p x T) ∧
      ∀ T, BPTrace Q e o K L i p x T → BFCover Q e o a n c W x T ∧ BFTable Q e o a n c W x y T := by
    intro x y rx ry pt
    obtain ⟨T,tr,_⟩ := bp_read w kc lc hi hp pn two en rx
    refine ⟨⟨T,tr⟩,?_⟩
    intro R rt
    have cover := bf_cover w kc lc hi hp pn two prime en curve nn qn qj Wn aa qs read anchor rx ry pt rt
    exact ⟨cover,bf_table w two en nn Wn Wpt ept npt bad badE badN aa qs read rx ry pt cover⟩
  refine ⟨read,anchor,?_,rows,?_⟩
  · obtain ⟨z,_,y,rz,ry,onZ,hit,_⟩ := bp_escape w kc lc hi hp pn two en curve nn qj ept badE
    refine bf_patterns w two en nn Wn Wpt ept npt ?_ ⟨z,y,rz,ry,onZ,hit⟩ read.2.2.1
    intro x v rx rv pt
    obtain ⟨⟨T,tr⟩,all⟩ := rows x v rx rv pt
    exact ⟨T,tr,(all T tr).2⟩
  intro x U y V T R rx rU pt ry rV other tr tr'
  have rn := zr_whole w (.inl prime.1)
  have rs := zr_neg w (zr_add w (zr_whole w (.inl (count_one w))) rn en) qs
  have incidence := read.2.2.2.2.2 x U y V rx rU pt ry rV other
  obtain ⟨cover,one⟩ := (rows x U rx rU pt).2 T tr
  have last := ((rows y V ry rV other).2 R tr').2
  exact ⟨incidence,incidence.symm.trans (bf_separate w aa rs rn (zr_neg w rn (an_swap w Wn))
    read rx rU pt ry rV other cover one last)⟩

#print axioms BFExact
#print axioms bf_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
