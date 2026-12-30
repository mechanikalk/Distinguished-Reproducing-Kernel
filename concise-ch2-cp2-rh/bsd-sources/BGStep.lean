import BGClosed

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

/-- A square-side point can be reconstructed from a square-side
    tangent source using at most one additional chord. For the
    attained z the source abscissa with a square trace is unique. -/
def BGStep (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n j c W k x U : X) : Prop :=
  ∃ z Z y V, BJPoint Q e o c z Z ∧ BGLink Q e o n j c x U z Z ∧
    BGExact Q e o K L i p n c W k z ∧
    BGSource Q e o c y V z ∧ BJTrace Q e o K L i p y ∧
    (∀ u Y, BGSource Q e o c u Y z → BJTrace Q e o K L i p u → SameRow Q u y) ∧
    ∀ S, BGClosed Q e o n c S → S W → S n → S y → S x

theorem bg_step (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (anchor : BJPoint Q e o c W o) (ept : BJPoint Q e o c e q) (npt : BJPoint Q e o c n j)
    (all : BFExact Q e o K L i p n q c W j k a) (tr : BJTrace Q e o K L i p n)
    (bad : ¬ BPFromContact Q e o c n)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (even : BJRule Q e o n c (BFEven Q e o n c W))
    (pt : BJPoint Q e o c x U) (sq : BJTrace Q e o K L i p x)
    (ne : ¬ SameRow Q n x) : BGStep Q e o K L i p n j c W k x U := by
  obtain ⟨z,Z,out,link,hit⟩ := bg_link w kc lc hi hp pn two en curve all npt tr bad trace even pt sq ne
  have exactAt := (bg_exact w kc lc hi hp pn two en curve nn qj Wn anchor all trace).mp hit
  obtain ⟨y,V,_,_,_,_,_,_,_,both,_,_,_,yes,_,_,unique⟩ := id exactAt
  refine ⟨z,Z,y,V,out,link,exactAt,both.1,yes,
    fun u Y src read => (unique u Y src.1).2.mp ⟨src,read⟩,?_⟩
  intro S closed base start sy
  have sz := closed y V y V z Z both.1.1 both.1.1 out (bg_third both.1) sy sy
  rcases link with eq|⟨_,_,_,back,_⟩
  · exact bg_rows w kc lc hi hp pn two en curve nn qj Wn anchor ept npt closed base start out pt (am_rev eq) sz
  exact closed n j z Z x U npt out pt back start sz

/-- The same reduction works in any family closed under measured
    lines. To establish coverage it suffices to reach the square side. -/
theorem bg_cover (w : rw_marked Q e o f M D P)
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
    {S₀ : X → Prop} (closed : BGClosed Q e o n c S₀) (base : S₀ W) (start : S₀ n)
    (side : ∀ x U, BJPoint Q e o c x U → BJTrace Q e o K L i p x → S₀ x) :
    ∀ x U, BJPoint Q e o c x U → S₀ x := by
  intro x U pt
  rcases hs_row_cases w x W with eq|ne
  · exact bg_rows w kc lc hi hp pn two en curve nn qj Wn anchor ept npt closed base start
      anchor pt (am_rev eq) base
  obtain ⟨_,xr⟩ := (an_group w).reversible.toProbeSum.total x n
  have live := fun h => ne ((an_group w).cancel (an_swap w xr) (an_swap w Wn)
    ((bp_blank w curve pt.1 pt.2.2 xr).mp h))
  obtain ⟨y,V,_,_,_,_,pair⟩ := bg_anchor w kc lc hi hp pn two en curve nn qj Wn pt live
  rcases bg_select all anchor trace pair with ⟨yes,_⟩|⟨yes,_⟩
  · exact side x U pt yes
  obtain ⟨_,other,_,_,_,_,_,_,_,_,_,_,_,back,_⟩ := pair
  exact closed W o y V x U anchor other pt back base (side y V other yes)

#print axioms BGStep
#print axioms bg_step
#print axioms bg_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
