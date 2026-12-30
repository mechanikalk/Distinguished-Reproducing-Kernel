import BYzBand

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

/-- For every odd prime and every linear term, the excess over
    the diagonal is a count bounded by twice the prime. The exact
    same excess determines the square total. -/
theorem byz_bound (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (up : am_mul Q e o u p v) :
    ∃ b d s, BYzSum Q e o p (fun x s => BYzSum Q e o p (BYzEqual Q e o A p x) s) b ∧
      rc_count Q e o d ∧ IntrinsicSum Q p d b ∧ Within Q e o d v ∧
      BYzSum Q e o p (BYzTrace Q e o A p) o ∧
      BYzSum Q e o p (BYzProd Q e o (BYzTrace Q e o A p) (BYzTrace Q e o A p)) s ∧ am_mul Q e o p d s := by
  obtain ⟨l,hl,le⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨t,three⟩ := (an_group w).reversible.toProbeSum.total u e
  have hu := rc_succ (count_one w) two
  obtain ⟨m,_,ul⟩ := cd_mul w hu hl
  have mu := ag_distrib w le ul (am_one_right w (cd_axis w hu)) up
  obtain ⟨b,read⟩ := byz_exist w (byz_pairs w hp hA) hp.1
  obtain ⟨d,hd,pd,dv⟩ := byz_band w hp hA two three (fun _ _ _ _ _ _ du => du)
    read le ul (an_swap w mu)
  obtain ⟨zero,s,energy,ps⟩ := byz_moment w hp hA two odd read pd
  exact ⟨b,d,s,read,hd,pd,dv,zero,energy,ps⟩

/-- With zero linear term the initial fiber has no excess at all. -/
theorem byz_tight (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (three : IntrinsicSum Q u e t) (le : IntrinsicSum Q l e p) (ul : am_mul Q e o u l v) :
    ∃ d s, rc_count Q e o d ∧ Within Q e o d v ∧
      BYzSum Q e o p (BYzProd Q e o (BYzTrace Q e o o p) (BYzTrace Q e o o p)) s ∧ am_mul Q e o p d s := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨b,read⟩ := byz_exist w (byz_pairs w hp ho) hp.1
  have first : ∀ x s d, SameRow Q x o → BYzSum Q e o p (BYzEqual Q e o o p x) s →
      IntrinsicSum Q e d s → Within Q e o d u → Within Q e o d o := by
    intro x s d xo row ed _
    have so := byz_first w hp xo row
    have do' := (an_group w).cancel ed ((rc_add_zero w am_refl).mpr am_refl) so
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr do'⟩
  obtain ⟨d,hd,pd,dv⟩ := byz_band w hp ho two three first read le ul
    (an_swap w ((rc_add_zero w am_refl).mpr am_refl))
  obtain ⟨_,s,energy,ps⟩ := byz_moment w hp ho two odd read pd
  exact ⟨d,s,hd,dv,energy,ps⟩

#print axioms byz_bound
#print axioms byz_tight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
