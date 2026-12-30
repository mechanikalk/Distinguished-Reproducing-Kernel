import BYnSign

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

/-- The same sign survives every change in the large-prime allowance
    of the original row, including the zero change. -/
def BYnKeep (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (i n z x : X) : Prop :=
  ∀ y t u g, BYmError Q e o G i n t → IntrinsicSum Q y t x →
    am_mul Q e o z y u → am_mul Q e o n n g → Smaller Q e o g u

theorem byn_keep (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hn : rc_count Q e o n)
    (zz : IntrinsicSum Q z z p)
    (sg : SameRow Q p q ∨ IntrinsicSum Q p q o)
    (err : ∀ t, BYmError Q e o G i n t → BEBox Q e o q c n t)
    (sq : am_mul Q e o n n a) (ca : am_mul Q e o c a b)
    (zx : am_mul Q e o z x v) (big : Smaller Q e o b v) :
    BYnKeep Q e o G i n p x := by
  intro y t u g error yt py nn
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,px,_⟩ := am_total w (ad_axis w py) x
  have vv := ad_right w grp zz zx zx px
  obtain ⟨d,bb⟩ := plus b b
  obtain ⟨m,pt,_⟩ := am_total w (ad_axis w py) t
  have mb := byn_bound w sg (err t error) pt sq ca
  have mj := ag_distrib w (an_swap w yt) pt py px
  have ha := count_mul w hn hn sq
  have gb := be_mono w ha (be_pos w hc nc)
    (am_move w (am_one_right w (cd_axis w ha)) am_refl am_refl (am_congr w sq nn am_refl am_refl))
    (aq_comm w ca (cd_axis w ha))
  obtain ⟨f',hf,nf,bf⟩ := big
  obtain ⟨r,ff⟩ := plus f' f'
  have dj : Smaller Q e o d j := ⟨r,count_add w hf hf ff,
    (ro_rise w (roc_nonnegative w hf) ⟨roc_nonnegative w hf,nf⟩ ff).2,bp_grid w bf bf vv bb ff⟩
  exact bh_then w gb (byn_sub w bb mj mb dj)

#print axioms BYnKeep
#print axioms byn_keep
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
