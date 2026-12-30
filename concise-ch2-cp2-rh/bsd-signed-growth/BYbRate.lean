import BYaReturn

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

/-- A lower estimate through N at cuts with successor d times
    an index at least b. R₀ lets us return a successful cut. -/
def BYbRate (Q : X → X → Prop) (e o : X) (F : X → X → Prop)
    (d z k b N : X) (R₀ : Prop) : Prop :=
  ∀ j n r x u v y, rc_count Q e o j → Within Q e o b j →
    rc_count Q e o n → ¬ SameRow Q n o → IntrinsicSum Q n e r →
    am_mul Q e o d j r → Within Q e o r N → BOTotal Q e o F n x →
    am_mul Q e o r r u → am_mul Q e o k u v → am_mul Q e o z x y →
    Within Q e o v y ∨ R₀

/-- A repeated prime refines the alignment and scales both sides equally. -/
theorem byb_repeat (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (out : BOData Q e o F) (same : BOAgree Q e o G F)
    (hk : rc_count Q e o k) (hz : Aligned Q e z)
    (hp : rc_count Q e o p) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ht : rc_count Q e o t) (dt : am_mul Q e o d t s)
    (pk : am_mul Q e o p k a) (pz : am_mul Q e o p z c)
    (old : BYbRate Q e o F t z k b N R₀) : BYbRate Q e o G s c a b N R₀ := by
  intro j n r x u v y hj bj hn nn nr sj lim read rr au cx
  obtain ⟨i,hi,dj⟩ := cd_mul w hd hj
  have ji := be_mono w hj (be_pos w hd nd) (am_one_right w (cd_axis w hj))
    (aq_comm w dj (cd_axis w hj))
  obtain ⟨g,ng⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hn
  have xg := bo_forward w (bo_sum_data w out)
    (fun _ _ _ _ _ => bo_forward w out same) read ng
  obtain ⟨l,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨m,zg,_⟩ := am_total w hz g
  have ti := bhc_assoc w (aq_comm w dt (cd_axis w ht)) dj sj
  rcases old i n r g u l m hi (within_trans w bj ji) hn nn nr ti lim ng rr ku zg with le|done
  · exact .inl (be_mono w hp le (bhc_assoc w pk ku au)
      (bhc_assoc w pz zg (am_move w cx am_refl xg am_refl)))
  exact .inr done

#print axioms BYbRate
#print axioms byb_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
