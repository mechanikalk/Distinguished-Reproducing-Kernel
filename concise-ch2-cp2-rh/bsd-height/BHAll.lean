import BHDescent
import BHMinimum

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


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

variable {S₀ : X → X → Prop}

/-- Any representative of the anchor can be recovered from the
    other two inputs of its line, with no row rule on S. -/
theorem bh_anchor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (Wn : IntrinsicSum Q W n o) :
    BJThird Q e o n n j e q W := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ne := fun eq => am_one_live w (grp.cancel two (zero e).2 eq)
  exact ⟨e,q,e,an_swap w en,ro_back w en (an_swap w Wn),am_one_left,
    .inl ⟨ne,o,⟨j,j,(ri_double w two).mp nn,am_one_left,(zero j).2⟩,
      ⟨q,q,en,am_one_left,(zero q).2⟩⟩⟩

/-- Close the other side with one line through the anchor. -/
theorem bh_all (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (anchor : BJPoint Q e o c W o) (ept : BJPoint Q e o c e q) (npt : BJPoint Q e o c n j)
    (all : BFExact Q e o K L i p n q c W j k a)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (reach : ∀ x U, BJPoint Q e o c x U → (BHReach Q e o n j c x U ↔ BJTrace Q e o K L i p x))
    (closed : BHClosed Q e o n c S₀) (base : S₀ W o) (start : S₀ n j)
    (pt : BJPoint Q e o c x U) : S₀ x U := by
  rcases hs_row_cases w x W with eq|ne
  · have se := closed W o n j e q anchor npt ept (bg_original w two en nn Wn).1 base start
    exact closed n j e q x U npt ept pt
      (bg_replace w (bh_anchor w two en nn Wn) (am_rev eq)) start se
  obtain ⟨_,xr⟩ := (an_group w).reversible.toProbeSum.total x n
  have live := fun h => ne ((an_group w).cancel (an_swap w xr) (an_swap w Wn)
    ((bp_blank w curve pt.1 pt.2.2 xr).mp h))
  obtain ⟨y,V,_,_,_,_,pair⟩ := bg_anchor w kc lc hi hp pn two en curve nn qj Wn pt live
  rcases bg_select all anchor trace pair with ⟨yes,_⟩|⟨yes,_⟩
  · exact (reach x U pt).mpr yes S₀ closed start
  obtain ⟨_,other,_,_,_,_,_,_,_,_,_,_,_,back,_⟩ := pair
  exact closed W o y V x U anchor other pt back base ((reach y V other).mpr yes S₀ closed start)

#print axioms bh_anchor
#print axioms bh_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
