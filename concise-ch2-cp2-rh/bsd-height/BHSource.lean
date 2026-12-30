import BHPrepare
import BHLower
import BHTangent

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

/-- The tangent calculation applies to every clearing count,
    without a minimality or a preferred sign assumption. -/
theorem bh_source (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (src : BGSource Q e o c x U z) (sq : BJTrace Q e o K L i p x)
    (size : BHSize Q e o n q x C) (clear : BHClear Q e o n z d)
    (twice : am_mul Q e o n C g) :
    SameRow Q n x ∨ Within Q e o g d := by
  obtain ⟨r,a,b,A,B,y,V,s,m,R,l,h,form,pair,Br,ab,lm,sign⟩ :=
    bh_prepare w kc lc hi hp pn two en curve nn qj Wn src.1 sq size
  obtain ⟨ha,hb,hC,_,_,_,aa,bb,_⟩ := id form
  have hn := rc_succ (count_one w) two
  have hk := count_mul w (rc_succ hn (an_swap w en)) (count_mul w hn hn nn) qj
  have hA := count_mul w ha ha aa
  have hB := count_mul w hb hb bb
  obtain ⟨S,hS,AA⟩ := cd_mul w hA hA
  obtain ⟨F,hF,BB⟩ := cd_mul w hB hB
  obtain ⟨T,hT,kF⟩ := cd_mul w hk hF
  obtain ⟨N,hN,gap⟩ := rc_distance w hS hT
  have num : BHNum Q e o k A B N := ⟨S,F,T,AA,BB,kF,hN,gap⟩
  obtain ⟨G,hG,lC⟩ := cd_mul w (count_mul w ha hb ab) hC
  obtain ⟨t,_,nG⟩ := cd_mul w hn hG
  obtain ⟨Y,_,dN⟩ := cd_mul w clear.1 hN
  have div := bh_tangent w kc lc hi hp pn two en curve form num ab lC nG dN clear src pair Br lm sign
  exact bh_lower w two en nn qj form pair.2.2.2.1 Br num ab lC nG clear.1 clear.2.1 dN div twice

#print axioms bh_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
