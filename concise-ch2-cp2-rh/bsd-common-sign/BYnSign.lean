import BYmEvery
import BYbSignStep
import BRcForward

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Removing an upper-bounded summand keeps the strict inequality on
    the other summand. The subtracted reading can have either sign. -/
theorem byn_sub (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z)
    (xa : Within Q e o x a) (cz : Smaller Q e o c z) : Smaller Q e o b y := by
  obtain ⟨v,xv⟩ := (an_group w).reversible.toProbeSum.total x b
  obtain ⟨d,hd,nd,vd⟩ := bh_then w (bds_harmonic_add w xa (bo_inside w) xv ab) cz
  exact ⟨d,hd,nd,an_swap w (az_difference w vd xy xv)⟩

/-- The bound on |k x| supplies an upper bound on z x for either sign of k. -/
theorem byn_bound (w : rw_marked Q e o f M D P)
    (sign : SameRow Q z k ∨ IntrinsicSum Q z k o)
    (box : BEBox Q e o k r n x) (zx : am_mul Q e o z x y)
    (sq : am_mul Q e o n n g) (rg : am_mul Q e o r g h) : Within Q e o y h := by
  have aux : ∃ v, am_mul Q e o k x v := by
    obtain ⟨u,_,_,ku,_⟩ := box
    exact ⟨u,ku⟩
  obtain ⟨v,kx⟩ := aux
  have bound := be_read w box kx sq rg
  rcases sign with eq|neg
  · exact bk_upper w (bo_box w (am_congr w kx zx (am_rev eq) am_refl) bound)
  exact bk_upper w (be_neg w (an_swap w (ad_right w (an_group w) neg zx kx am_zero_left)) bound)

/-- A failed box selects one orientation before any prime products
    are supplied. The oriented magnitude is taken at the larger scale. -/
theorem byn_orient (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (sk : am_mul Q e o s k l) (sr : am_mul Q e o s r a)
    (hn : rc_count Q e o n) (hx : Whole Q e o x)
    (sq : am_mul Q e o n n g) (ag : am_mul Q e o a g h) :
    BEBox Q e o k r n x ∨
      ∃ z v, (SameRow Q z l ∨ IntrinsicSum Q z l o) ∧ am_mul Q e o z x v ∧ Smaller Q e o h v := by
  have hl := count_mul w hs hk sk
  obtain ⟨z,v,sign,zx,hv⟩ := byb_sign_start w hl hx
  rcases bds_bound w (.inl hv) (count_mul w (count_mul w hs hr sr) (count_mul w hn hn sq) ag)
    with big|small
  · exact .inr ⟨z,v,sign,zx,big⟩
  obtain ⟨u,lx,_⟩ := am_total w (cd_axis w hl) x
  refine .inl (be_reduce w hs ns hk hr hn hx sk sr ⟨u,g,h,lx,sq,ag,v,hv,small,?_⟩)
  rcases sign with eq|neg
  · exact .inl (am_congr w lx zx (am_rev eq) am_refl)
  exact .inr (ad_right w (an_group w) neg zx lx am_zero_left)

#print axioms byn_sub
#print axioms byn_bound
#print axioms byn_orient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
