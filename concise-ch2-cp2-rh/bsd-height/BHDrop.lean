import BHUpper
import BHSource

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

/-- The initial target and the last source meet at a single
    measured tangent output. Compare their bounds on one count. -/
theorem bh_drop (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (pt : BJPoint Q e o c x U) (sq : BJTrace Q e o K L i p x)
    (size : BHSize Q e o n q x C) (link : BGLink Q e o n j c x U z Z)
    (src : BGSource Q e o c y V z) (side : BJTrace Q e o K L i p y)
    (other : BHSize Q e o n q y H) :
    SameRow Q n y ∨ Smaller Q e o H C := by
  have hn := rc_succ (count_one w) two
  have hC := bh_size_count size
  have hH := bh_size_count other
  obtain ⟨t,_,nC⟩ := cd_mul w hn hC
  obtain ⟨g,_,nH⟩ := cd_mul w hn hH
  obtain ⟨d,clear,dt⟩ := bh_upper w kc lc hi hp pn two en curve nn qj Wn pt sq size link ((ri_double w two).mp nC)
  rcases bh_source w kc lc hi hp pn two en curve nn qj Wn src side other clear nH with eq|le
  · exact .inl eq
  exact .inr (smaller_cancel w hH hC hn nH nC (bh_then w le dt))

#print axioms bh_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
