import BSFour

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

/-- All points and all chords of the selected member, at one
    specified signed displacement. -/
def BSReading (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n q c W a : X) : Prop :=
  ¬ ZRational Q e o a ∧ BSPoint Q e o K L i p c a ∧
    BSEquivalence Q e o a ∧ BSChords Q e o a n q c ∧
    BSFour Q e o K L i p a n q c W ∧
    ∀ x U y V, ZRational Q e o x → ZRational Q e o U → FibrePoint Q e o c x U →
      ZRational Q e o y → ZRational Q e o V → FibrePoint Q e o c y V →
        (BSAgree Q e o a x y ↔ BSRelated Q e o n c x U y V)

theorem bs_reading (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (Wpt : FibrePoint Q e o c W o)
    (ept : FibrePoint Q e o c e q) (npt : FibrePoint Q e o c n j)
    (inf : BPInfinite Q e o K L i p n q c)
    (badW : ¬ BPFromContact Q e o c W) (badE : ¬ BPFromContact Q e o c e)
    (badN : ¬ BPFromContact Q e o c n)
    (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o) :
    BSReading Q e o K L i p n q c W a := by
  have re := zr_whole w (.inl (count_one w))
  have rn := zr_add w re re two
  have rs := zr_neg w (zr_add w re rn en) qs
  have na : ¬ ZRational Q e o a := fun ra =>
    (bsd_rational w kc lc hi ra ((hj_trace w kc lc hi hp pn aa en).mpr qs)).2 am_refl
  have point := bs_point w kc lc hi hp pn two en curve nn qj aa qs na
  have eqv := bs_equivalence w aa rs na
  have law := bs_chords w kc lc hi hp pn two en curve aa rs na qs point
  exact ⟨na,point,eqv,law,
    bs_four w aa rs na point eqv law inf two en nn Wn Wpt ept npt badW badE badN,
    fun _ _ _ _ => bs_related w rn eqv law⟩

/-- This obstruction is needed on the same member and prime,
    with no second choice of the parameters. -/
theorem bs_obstruction (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (pt : FibrePoint Q e o c n j) :
    BPTrace Q e o K L i p n j ∧ BPSquare Q e o j ∧ ¬ BPFromContact Q e o c n := by
  have re := zr_whole w (.inl (count_one w))
  have rn := zr_add w re re two
  have add := an_swap w (az_rotate w two en ((ri_double w two).mp nn))
  have read : BPTrace Q e o K L i p n j :=
    ⟨e,two,(hj_trace w kc lc hi hp pn am_one_left en).mpr add⟩
  refine ⟨read,⟨n,rn,nn⟩,?_⟩
  intro src
  obtain ⟨_,_,_,rb,bb,eb,xx,_,ra,aa⟩ :=
    (bc_iff w kc lc hi hp pn two en curve nn qj rn (zr_mul w rn rn nn) pt two read).mp src
  exact bc_unit_test w two en nn rb bb eb xx ra aa

#print axioms BSReading
#print axioms bs_reading
#print axioms bs_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
