import BYeScan
import BCeWide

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

/-- The actual magnitude of the one-step change of the signed total.
    It is fixed before comparing any grid prefixes. -/
theorem bye_change (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : CountPrime Q e o p) :
    ∃ a, BSmSize Q e o (BOScan Q e o G o) p a ∧
      (∀ b, BSmSize Q e o (BOScan Q e o G o) p b → SameRow Q a b) ∧
      ∀ n u v, rc_count Q e o n → IntrinsicSum Q n e p →
        BOTotal Q e o G n u → BOTotal Q e o G p v →
        IntrinsicSum Q u a v ∨ IntrinsicSum Q v a u := by
  have sums := bo_sum_data w data
  have mag := bmag_size_data w sums
  obtain ⟨a,read⟩ := mag.1 p hp.1 hp.2.1
  refine ⟨a,read,fun b h => mag.2.2 p p a b hp.1 hp.2.1 am_refl read h,?_⟩
  intro n u v hn np nu pv
  obtain ⟨_,x,px,sg⟩ := read
  have ux := bk_next w sums hn np nu px pv
  rcases sg with xa|ax
  · exact .inl ((ag_rows w am_refl xa am_refl).mp ux)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact .inr (defect_assoc w ux (an_swap w ax) (zero u).2)

/-- At every fixed magnification d, the tolerance d times this change
    fits inside a quarter of the returned square at all late primes. -/
theorem bye_quarter (w : rw_marked Q e o f M D P)
    (small : BCrSmall Q e o G) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    BVOutside Q e o (fun p => ∀ m a k r s, am_mul Q e o p p m →
      BSmSize Q e o (BOScan Q e o G o) p a → am_mul Q e o d a k →
      IntrinsicSum Q k k r → IntrinsicSum Q r r s → Within Q e o s m) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,dd⟩ := plus d d
  obtain ⟨j,ii⟩ := plus i i
  have hi := count_add w hd hd dd
  have hj := count_add w hi hi ii
  obtain ⟨l,two⟩ := plus e e
  have ni := aq_live w ((ri_double w two).mpr dd) (ri_two_live w two) nd
  have nj := aq_live w ((ri_double w two).mpr ii) (ri_two_live w two) ni
  obtain ⟨b,hb,late⟩ := small j hj nj
  refine bv_map (bce_after w hb) ?_
  rintro p hp ⟨z,hz,_,bz⟩ m a k r s pp mag da kk rr
  obtain ⟨u,ia,_⟩ := am_total w (cd_axis w hi) a
  obtain ⟨v,ja,_⟩ := am_total w (cd_axis w hj) a
  have kr := (an_group w).single (ad_right w (an_group w) dd da da ia) kk
  have rs := (an_group w).single
    ((ag_rows w kr kr am_refl).mp (ad_right w (an_group w) ii ia ia ja)) rr
  exact bk_upper w (bo_box w rs (bsm_charge w hj mag ja
    (fun _ _ pa mul => late p _ _ m hp.1 hp.2.1 ⟨z,hz,bz⟩ pa mul pp)))

#print axioms bye_change
#print axioms bye_quarter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
