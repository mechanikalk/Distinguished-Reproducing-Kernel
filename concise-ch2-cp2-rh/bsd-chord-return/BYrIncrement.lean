import BYqModel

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

/-- Retain the signed total and the rest of the same spacing sum at
    the same prime. Their sum changes by one in the next divisor pass. -/
def BYrIncrement (Q : X → X → Prop) (e o A B h p : X) : Prop :=
  ∀ i j F G, BORepeat Q e o (BUCoeff Q e o A B h) i F → IntrinsicSum Q i e j →
    BORepeat Q e o (BUCoeff Q e o A B h) j G →
    ∃ a v s u x t y, rc_count Q e o a ∧ IntrinsicSum Q a e p ∧
      BOTotal Q e o F p v ∧ BOScan Q e o (BLRest Q e o F (BLWeight Q e o F) p) o a s ∧
      IntrinsicSum Q v s u ∧ BOTotal Q e o G p x ∧
      BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) p) o a t ∧
      IntrinsicSum Q x t y ∧ IntrinsicSum Q u e y

theorem byr_increment (w : rw_marked Q e o f M D P)
    (law : BUReading Q e o A B h) (hp : CountPrime Q e o p)
    (same : BCuBalance Q e o A B h p N) : BYrIncrement Q e o A B h p := by
  intro i j F G path ij next
  rcases rc_cases hp.1 with po|⟨a,ha,ap⟩
  · exact (hp.2.1 po).elim
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨z,index⟩ := (bo_sum_data w (bo_sum_data w (bl_index w))).1 p hp.1 hp.2.1
  have take : ∀ i F, BORepeat Q e o (BUCoeff Q e o A B h) i F →
      ∃ v s u l, BOTotal Q e o F p v ∧
        BOScan Q e o (BLRest Q e o F (BLWeight Q e o F) p) o a s ∧
        IntrinsicSum Q v s u ∧ IntrinsicSum Q u N l ∧
        ∃ b, IntrinsicSum Q e i b ∧ IntrinsicSum Q z b l := by
    intro k H run
    have data := law.2.2.2 k H run
    obtain ⟨v,total⟩ := data.2.1.1 p hp.1 hp.2.1
    obtain ⟨s,rest⟩ := bo_exists w (bl_rest_data w data.1 (bl_data w data.1) hp.1)
      (rc_null am_refl) ha
    obtain ⟨b,ek⟩ := plus e k
    obtain ⟨l,zb⟩ := plus z b
    obtain ⟨u,vs⟩ := plus v s
    exact ⟨v,s,u,l,total,rest,vs,(same k H run b ek).2 a v s z u l ha ap total rest
      index vs zb,b,ek,zb⟩
  obtain ⟨v,s,u,l,total,rest,vs,un,b,ei,zb⟩ := take i F path
  obtain ⟨x,t,y,m,total',rest',xt,yn,c,ej,zc⟩ := take j G next
  have be := defect_assoc w ei ij ej
  have le := defect_assoc w zb be zc
  obtain ⟨d,ue⟩ := plus u e
  have dy := grp.cancel (an_swap w (bp_swap w un le ue)) (an_swap w yn) am_refl
  exact ⟨a,v,s,u,x,t,y,ha,ap,total,rest,vs,total',rest',xt,
    (ag_rows w am_refl am_refl dy).mp ue⟩

#print axioms BYrIncrement
#print axioms byr_increment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
