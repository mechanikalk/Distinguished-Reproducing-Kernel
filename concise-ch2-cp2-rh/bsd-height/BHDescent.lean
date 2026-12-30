import BHReach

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

/-- Strong count induction removes the size relation from the
    conclusion. The initial point also covers an exceptional source. -/
theorem bh_descent (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (npt : BJPoint Q e o c n j) (bad : ¬ BPFromContact Q e o c n)
    (step : ∀ x U, BJPoint Q e o c x U → BJTrace Q e o K L i p x → ¬ SameRow Q n x →
      BGStep Q e o K L i p n j c W k x U)
    (pt : BJPoint Q e o c x U) (sq : BJTrace Q e o K L i p x) :
    BHReach Q e o n j c x U := by
  obtain ⟨C,size⟩ := bh_size w kc lc hi hp pn two en curve nn qj pt sq
  let S := fun H => ∀ y V, BJPoint Q e o c y V → BJTrace Q e o K L i p y →
    BHSize Q e o n q y H → BHReach Q e o n j c y V
  suffices S C from this x U pt sq size
  refine row_count_descent w S ?_ (bh_size_count size)
  intro H _ ih a A point side level
  rcases hs_row_cases w n a with same|ne
  · exact bh_first w kc lc hi hp pn two en curve nn npt bad point same
  obtain ⟨z,Z,y,V,out,link,_,src,ys,_,_⟩ := step a A point side ne
  obtain ⟨D',next⟩ := bh_size w kc lc hi hp pn two en curve nn qj src.1 ys
  refine bh_back w npt point out link src ?_
  rcases bh_drop w kc lc hi hp pn two en curve nn qj Wn point side level link src ys next with eq|lt
  · exact bh_first w kc lc hi hp pn two en curve nn npt bad src.1 eq
  exact ih D' (bh_size_count next) lt y V src.1 ys next

/-- The one-point closure has an independent recognition rule. -/
theorem bh_reach (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (npt : BJPoint Q e o c n j) (bad : ¬ BPFromContact Q e o c n)
    (step : ∀ x U, BJPoint Q e o c x U → BJTrace Q e o K L i p x → ¬ SameRow Q n x →
      BGStep Q e o K L i p n j c W k x U)
    (tr : BJTrace Q e o K L i p n)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (pt : BJPoint Q e o c x U) :
    BHReach Q e o n j c x U ↔ BJTrace Q e o K L i p x := by
  refine ⟨?_,bh_descent w kc lc hi hp pn two en curve nn qj Wn npt bad step pt⟩
  intro reach
  refine reach (fun x _ => BJTrace Q e o K L i p x) ?_ tr
  intro a A b B z Z pa pb pz line left right
  exact (trace a A b B z Z pa pb pz line).mpr ⟨fun _ => right,fun _ => left⟩

#print axioms bh_descent
#print axioms bh_reach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
