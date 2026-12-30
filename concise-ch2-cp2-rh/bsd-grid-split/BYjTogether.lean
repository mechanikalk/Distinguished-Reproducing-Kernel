import BYjScale
import BYjCompare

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

/-- The same cutoff precedes the endpoint, the mark and all readings.
    Both tests use the original factor s = n². The fourth power only
    arises from clearing this factor in the weighted scan. -/
def BYjTogether (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m j, rc_count Q e o m → IntrinsicSum Q m m j → ∃ b, rc_count Q e o b ∧
    ∀ n s F x v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
    am_mul Q e o n n s → BOData Q e o F → BYjWeight Q e o F →
    BOTotal Q e o (BODiv Q e o G) n x →
    BOScan Q e o (BLAt Q e o G (BYjRest Q e o s F) n) o n v →
    ∃ u a y,
      BOScan Q e o (BLAt Q e o (BODiv Q e o G) F n) o n u ∧
      BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G) F n)) o n a ∧
      Box Q e o u a ∧ BEBox Q e o j s n a ∧
      am_mul Q e o s x y ∧ IntrinsicSum Q u v y ∧
      (BEBox Q e o j e n x → BEBox Q e o m s n v) ∧
      (BEBox Q e o j s n v → BEBox Q e o m e n x)

theorem byj_together (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (linear : BGrLinear Q e o k (BODiv Q e o G)) :
    BYjTogether Q e o G := by
  intro m j hm mm
  have hj := count_add w hm hm mm
  have out := bo_repeat_data w data
  obtain ⟨b,hb,late⟩ := byj_scale_all w out hk linear hj
  refine ⟨b,hb,?_⟩
  intro n s F x v hn nz bn nn coeff weight total rest
  have hs := count_mul w hn hn nn
  have pr := bl_at_data w out coeff hn
  obtain ⟨u,scan⟩ := bo_exists w pr (rc_null am_refl) hn
  obtain ⟨a,abs,ua⟩ := bsm_size w pr scan
  obtain ⟨t,_,ss⟩ := cd_mul w hs hs
  obtain ⟨y,sx,_⟩ := am_total w (cd_axis w hs) x
  obtain ⟨l,ja,_⟩ := am_total w (cd_axis w hj) a
  obtain ⟨r,ju,_⟩ := am_total w (cd_axis w hj) u
  have uv := byj_transfer w data coeff hn hs scan rest total sx
  have hx := bo_signed w (bo_sum_data w out) total
  have hv := bo_signed w (bl_at_data w data (byj_rest w coeff hs) hn) rest
  exact ⟨u,a,y,scan,abs,ua,⟨l,s,t,ja,nn,ss,late n s t a l hn bn nn ss F weight (.inr abs) ja⟩,
    sx,uv,byj_compare w hm mm hn hs (aq_live w nn nz nz) hx hv sx uv
      ⟨r,s,t,ju,nn,ss,late n s t u r hn bn nn ss F weight (.inl scan) ju⟩⟩

#print axioms BYjTogether
#print axioms byj_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
