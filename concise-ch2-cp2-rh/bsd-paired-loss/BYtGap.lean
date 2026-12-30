import BYtTogether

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

/-- Independently of either rank test, even two readings chosen after
    the endpoint give the same residual up to a uniformly small gap. -/
def BYtGap (Q : X → X → Prop) (e o t d : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
    ∀ F H v r, BOData Q e o F → BYtWeight Q e o t d F →
      BOData Q e o H → BYtWeight Q e o t d H →
      BOScan Q e o (BLAt Q e o G (BYjRest Q e o n F) n) o n v →
      BOScan Q e o (BLAt Q e o G (BYjRest Q e o n H) n) o n r →
      ∃ i, IntrinsicSum Q v i r ∧ BEBox Q e o m n n i

theorem byt_gap (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (joint : BYtTogether Q e o t d G) : BYtGap Q e o t d G := by
  intro m hm
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,mm⟩ := plus m m
  obtain ⟨b,hb,late⟩ := joint m j hm mm
  refine ⟨b,hb,?_⟩
  intro n hn nz bn F H v r first low second high left right
  have out := bo_repeat_data w data
  obtain ⟨x,total⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
  obtain ⟨u,_,_,_,scan,_,_,ua,az,cap,nx,uv,_⟩ := late n F x v hn nz bn first low total left
  obtain ⟨s,_,_,_,other,_,_,sa,at',top,_⟩ := late n H x r hn nz bn second high total right
  have sr := byj_transfer w data second hn hn other right total nx
  obtain ⟨q,sq,_⟩ := grp.inverse s
  obtain ⟨i,uq⟩ := plus u q
  have isu := ro_back w uq (an_swap w sq)
  obtain ⟨l,iv⟩ := plus i v
  have lr := grp.cancel (az_rotate w (an_swap w isu) iv uv) sr am_refl
  have hu := bo_signed w (bl_at_data w out first hn) scan
  have hs := bo_signed w (bl_at_data w out second hn) other
  have hi := whole_add w hu (whole_neg w hs sq) uq
  have hj := count_add w hm hm mm
  obtain ⟨k,two⟩ := plus e e
  obtain ⟨_,nn⟩ := plus n n
  exact ⟨i,an_swap w ((ag_rows w am_refl am_refl lr).mp iv),
    be_reduce w (rc_succ (count_one w) two) (ri_two_live w two) hm hn hn hi
      ((ri_double w two).mpr mm) ((ri_double w two).mpr nn)
      (be_diff w hj hn hn (byt_inside w hj ua az cap) (byt_inside w hj sa at' top) isu nn)⟩

#print axioms BYtGap
#print axioms byt_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
