import BYcRead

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

/-- At every multiple d*j in the given interval, compare the
    cleared signed first scan to a common value k. -/
def BYcRate (Q : X → X → Prop) (e o : X) (G : X → X → Prop)
    (l b N d z k : X) (R₀ : Prop) : Prop :=
  ∀ j n x y, rc_count Q e o j → Within Q e o b j → am_mul Q e o d j n →
    Within Q e o n N → BOScan Q e o (BSpSlice Q e o G l) o n x →
    am_mul Q e o z x y → Within Q e o k y ∨ R₀

theorem byc_expand (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j n) : Within Q e o j n :=
  be_mono w hj (be_pos w hp np) (am_one_right w (cd_axis w hj)) (aq_comm w pj (cd_axis w hj))

theorem byc_repeat (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hd : rc_count Q e o d) (hz : Aligned Q e z)
    (dd : am_mul Q e o p p a) (ad : am_mul Q e o a d c)
    (pz : am_mul Q e o p z u) (pk : am_mul Q e o p k v)
    (old : BYcRate Q e o G l b N d z k R₀) : BYcRate Q e o G l b N c u v R₀ := by
  intro j n x y hj bj cj lim scan ux
  have ha := count_mul w hp hp dd
  obtain ⟨i,hi,aj⟩ := cd_mul w ha hj
  obtain ⟨r,zx,_⟩ := am_total w hz x
  have di := bhc_assoc w (aq_comm w ad (cd_axis w hd)) aj cj
  rcases old i n x r hi (within_trans w bj (byc_expand w ha (aq_live w dd np np) hj aj))
    di lim scan zx with le|done
  · exact .inl (be_mono w hp le pk (bhc_assoc w pz zx ux))
  exact .inr done

#print axioms BYcRate
#print axioms byc_expand
#print axioms byc_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
