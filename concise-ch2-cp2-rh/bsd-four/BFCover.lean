import BFAnchor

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

/-- Exhaustion, keeping the live trace square test. The nonsquare
    case includes the point on the blank vertical. -/
def BFCover (Q : X → X → Prop) (e o a n c W x T : X) : Prop :=
  (BPSquare Q e o T ∧ (BPFromContact Q e o c x ∨ BSAgree Q e o a x n)) ∨
  (¬ BPSquare Q e o T ∧ (BSAgree Q e o a x W ∨ BSAgree Q e o a x e))

theorem bf_cover (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qn : am_mul Q e o q n h) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o)
    (read : BSReading Q e o K L i p n q c W a) (anchor : BFAnchor Q e o a n c W k)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c x y)
    (tr : BPTrace Q e o K L i p x T) : BFCover Q e o a n c W x T := by
  obtain ⟨r,xr⟩ := (an_group w).reversible.toProbeSum.total x n
  have filter := bp_filter w kc lc hi hp pn two en curve nn qj rx ry pt xr tr
  rcases ro_cases w r with zero|nr
  · have same := (an_group w).cancel (an_swap w xr) (an_swap w Wn) zero
    exact .inr ⟨fun sq => (filter.mp sq).1 zero,.inl (read.2.2.1.1 x W rx same)⟩
  obtain ⟨z,v,t,rz,rv,onZ,_,zt,_,nt,exchange,which,apart⟩ := anchor x y r rx ry pt xr nr
  rcases which with square|other
  · exact .inl ⟨filter.mpr ⟨nr,square⟩,bf_short w kc lc hi hp pn two prime en curve nn
      qn qj aa qs read.1 rx ry pt xr nr square⟩
  refine .inr ⟨fun sq => apart ⟨(filter.mp sq).2,other⟩,?_⟩
  rcases bf_short w kc lc hi hp pn two prime en curve nn qn qj aa qs read.1 rz rv onZ zt nt other
    with hit|same
  · exact .inl (exchange.2.2.1.mpr hit)
  exact .inr (exchange.1.mpr same)

#print axioms BFCover
#print axioms bf_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
