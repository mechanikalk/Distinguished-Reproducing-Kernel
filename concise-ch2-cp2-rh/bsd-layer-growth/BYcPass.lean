import BYcFresh
import BYcUpper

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

/-- Only the actual depth-i row obtained by omitting the primes
    already visited. Both estimates read that very same row. -/
def BYcPass (Q : X → X → Prop) (e o A B h i t l b N z k v x y : X) (R₀ : Prop) : Prop :=
  ∃ g H a, rc_count Q e o g ∧ ¬ SameRow Q g o ∧
    BORepeat Q e o (BUCoeff Q e o A B g) i H ∧
    (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → ¬ CountDvd Q e o p h →
      ¬ CountDvd Q e o p g ∧ ∀ u, BUCoeff Q e o A B h p u → BUCoeff Q e o A B g p u) ∧
    BOScan Q e o (BSpSlice Q e o (BSmSize Q e o H) l) o N a ∧
    (∀ r s, am_mul Q e o y a r → am_mul Q e o t v s → Within Q e o r s) ∧
    ∀ d w r, am_mul Q e o t t d → am_mul Q e o t z w → am_mul Q e o x k r →
      BYcRate Q e o H l b N d w r R₀

theorem byc_pass_unit (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (scan : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o N v)
    (base : BYcRate Q e o G l b N e z k R₀) (te : SameRow Q t e) :
    BYcPass Q e o A B h i t l b N z k v e e R₀ := by
  refine ⟨h,G,v,hh,nh,path,fun _ _ _ ph => ⟨ph,fun _ hit => hit⟩,scan,?_,?_⟩
  · intro r s ev tv
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w ev tv (am_rev te) am_refl)⟩
  intro d u r tt tz ek j n α β hj bj dj lim read ux
  have de := am_congr w tt am_one_left te te
  have uz := am_congr w tz am_one_left te am_refl
  have rk := am_congr w ek am_one_left am_refl am_refl
  rcases base j n α β hj bj (am_move w dj de am_refl am_refl) lim read
    (am_move w ux uz am_refl am_refl) with le|done
  · exact .inl (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr rk⟩ le)
  exact .inr done

theorem byc_pass_upper (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hy : rc_count Q e o y)
    (ha : rc_count Q e o a) (ht : rc_count Q e o t)
    (prod : am_mul Q e o p t s) (dy : am_mul Q e o d y q)
    (old : ∀ r s, am_mul Q e o y a r → am_mul Q e o t v s → Within Q e o r s)
    (now : ∀ r s, am_mul Q e o d c r → am_mul Q e o p a s → Within Q e o r s) :
    ∀ r j, am_mul Q e o q c r → am_mul Q e o s v j → Within Q e o r j := by
  intro r j qc sv
  obtain ⟨u,dc,_⟩ := am_total w (ad_axis w dy) c
  obtain ⟨x,_,pa⟩ := cd_mul w hp ha
  obtain ⟨g,hg,ya⟩ := cd_mul w hy ha
  obtain ⟨n,_,pg⟩ := cd_mul w hp hg
  obtain ⟨m,tv,_⟩ := am_total w (cd_axis w ht) v
  exact within_trans w
    (be_mono w hy (now u x dc pa) (bhc_assoc w (aq_comm w dy (cd_axis w hy)) dc qc)
      (packet_commute w pa ya pg))
    (be_mono w hp (old g m ya tv) pg (bhc_assoc w prod tv sv))

#print axioms BYcPass
#print axioms byc_pass_unit
#print axioms byc_pass_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
