import BYbSign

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

/-- Ask for the alternative beyond both cutoffs. A violation there
    would contradict the bound on that very same signed total. -/
theorem byb_bound (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b)
    (bound : BEAfter Q e o F e k)
    (alt : ∀ a, rc_count Q e o a → BYbSmall Q e o F m a ∨ BXqSpike Q e o F k a) :
    BYbSmall Q e o F m b := by
  obtain ⟨c,hc,late⟩ := bound
  obtain ⟨a,bc⟩ := (an_group w).reversible.toProbeSum.total b c
  rcases alt a (count_add w hb hc bc) with
    ⟨r,s,v,u,hr,nr,ar,read,cost,ms,box⟩|⟨n,x,r,v,hn,nn,an',read,sq,kr,bad⟩
  · exact ⟨r,s,v,u,hr,nr,within_trans w ⟨c,hc,bc⟩ ar,read,cost,ms,box⟩
  have cn := within_trans w ⟨b,hb,an_swap w bc⟩ an'
  exact (bad (be_read w (late n x hn nn cn read) am_one_left sq kr)).elim

/-- A strict excess over the absolute total is at least one unit.
    The same comparison therefore supplies every scaled unit bound. -/
theorem byb_unit (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (data : BOData Q e o F) (hz : Aligned Q e z)
    (hC : rc_count Q e o γ) (Cz : am_mul Q e o γ z δ)
    (dom : ∀ n x a y, rc_count Q e o n → Within Q e o β n →
      BOTotal Q e o F n x → BOTotal Q e o (BSmSize Q e o F) n a →
      am_mul Q e o z x y → Smaller Q e o a y ∨ R₀) :
    ∀ n x y, rc_count Q e o n → Within Q e o β n → BOTotal Q e o F n x →
      am_mul Q e o δ x y → Within Q e o γ y ∨ R₀ := by
  intro n x y hn lim total dx
  obtain ⟨a,cost⟩ := bo_exists w (bo_sum_data w (bmag_size_data w data)) (rc_null am_refl) hn
  obtain ⟨u,zx,_⟩ := am_total w hz x
  rcases dom n x a u hn lim total cost zx with ⟨d,hd,nd,ad⟩|done
  · have eu := within_trans w (be_pos w hd nd) ⟨a,byb_sign_count w cost,an_swap w ad⟩
    exact .inl (be_mono w hC eu (am_one_right w (cd_axis w hC)) (bhc_assoc w Cz zx dx))
  exact .inr done

#print axioms byb_bound
#print axioms byb_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
