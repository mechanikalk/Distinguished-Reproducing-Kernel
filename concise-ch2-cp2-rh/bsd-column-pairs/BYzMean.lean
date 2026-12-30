import BYzMixBase
import BYzTrace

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

/-- As B runs once through the residue labels, each ordinate enters
    once. This includes zero and both signs of every nonzero pair. -/
theorem byz_once (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a) : BYzSum Q e o p (BYzRoot Q e o p a) p := by
  have src := byz_range w hp ha
  obtain ⟨s,scan⟩ := bcv_full w hp.1
  refine byz_tally w hp.1 (bcv_steps w src) ?_ scan
  intro t ht tp V test c j read
  exact ⟨V,j,bcv_row w src ht tp test,read⟩

theorem byz_mass (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (sq : am_mul Q e o p p m) :
    BYzSum Q e o p (fun B c => BYzSum Q e o p (BYzCol Q e o A p B) c) m := by
  have rows := fun B hB => byz_col (B:=B) w hp hA (.inl hB)
  have cols := fun x hx => byz_vary (x:=x) w hp hA hx
  have all := byz_sums (R':=fun x B v => BYzCol Q e o A p B x v) w cols rows hp.1
  obtain ⟨c,read⟩ := byz_exist w (byz_curve w hp hA) hp.1
  obtain ⟨d,other⟩ := byz_exist w all hp.1
  have cd := byz_swap (R':=BYzCol Q e o A p) w rows cols hp.1 hp.1 read other
  obtain ⟨s,sum⟩ := byz_exist w (byz_const w (.inl hp.1)) hp.1
  have ds : SameRow Q d s := by
    refine byz_match w (byz_const w (.inl hp.1)) ?_ other sum
    intro x u v hx line vp
    obtain ⟨a,xa⟩ := byz_cubic w hA hx
    have ha := byz_whole w hA hx xa
    refine am_trans (byz_match w (byz_root w hp ha) ?_ line (byz_once w hp ha)) (am_rev vp)
    rintro B r t hB ⟨b,xb,br⟩ at'
    exact byz_root_same w hp (byz_cubic_same w am_refl xb xa) am_refl br at'
  have sm := am_congr w (byz_constant w (.inl hp.1) hp.1 sum) sq am_refl am_refl
  exact ba_fold_move w read (am_trans cd (am_trans ds sm))

#print axioms byz_once
#print axioms byz_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
