import BZaCharge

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Fix the first two entries. Read each nonzero scale at the
    linear entry it actually supplies, retaining all coincidences. -/
theorem bza_pay (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (na : ¬ BVNull Q e o p A)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g)
    (four : IntrinsicSum Q u u k) (ng : ¬ CountDvd Q e o p g)
    (hq : rc_count Q e o q) (qp : Smaller Q e o q p) (nq : ¬ SameRow Q q o)
    (hc : rc_count Q e o c)
    (initial : BZaTrace Q e o p e o A B a)
    (aa : am_mul Q e o a a b) (bb : am_mul Q e o b b v) (hv : rc_count Q e o v)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e p)
    (lv : am_mul Q e o l v m)
    (read : BYzSum Q e o p (fun d y => BYzSum Q e o p (BZaPower Q e o p q c d) y) s)
    (ks : am_mul Q e o k s y) : Within Q e o m y := by
  obtain ⟨h,r,z,C,hh,qh,rr,zr,cc⟩ := bza_quadratic w hp two three ng hq qp nq hc
  have hr := count_mul w hq hh qh
  have hC := count_add w (count_add w hr hr rr) hr zr
  obtain ⟨j,hj,ch⟩ := cd_mul w hC hh
  obtain ⟨i,n,qi,An,hn,live⟩ := bza_leading w hp hA na hq qp nq
  have data := bza_last w hp (bza_fold w hp (bza_power w hp))
    (a:=o) (.inl (rc_null am_refl)) (.inl hq) (.inl hc)
  have hu := rc_succ (count_one w) two
  refine bza_pack w hp (bza_fourth w hp (.inl hj) hn)
    (fun _ _ _ _ hd dp => bza_four w hp (.inl hj) hn live two four hd dp)
    data ?_ read hv ?_ le hl (count_add w hu hu four) lv ks
  · intro d x hd col
    exact bza_count w (fun _ _ he => bza_power_count w hp (.inl hq) (.inl hc) (.inl hd) (.inl he)) col
  intro t d x ht tp nt hd _ td col
  obtain ⟨D,E,hD,hE,orbit,match'⟩ := bza_orbit_at w hp hA hB hq hh qh rr zr ch qi An ht
  exact bza_at_label w hp hA hB hq qp nq hh ht tp nt (.inl hC) hD hE orbit hc hd
    cc (bza_four_equal w hp match' td) initial aa bb col

theorem bza_cost (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (na : ¬ BVNull Q e o p A)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g)
    (four : IntrinsicSum Q u u k) (ng : ¬ CountDvd Q e o p g)
    (initial : BZaTrace Q e o p e o A B a)
    (aa : am_mul Q e o a a b) (bb : am_mul Q e o b b v) (hv : rc_count Q e o v)
    (ht : rc_count Q e o t) (te : IntrinsicSum Q t e p)
    (tv : am_mul Q e o t v l) (pl : am_mul Q e o p l j) (tj : am_mul Q e o t j x)
    (read : BZaSum Q e o p (BZaPower Q e o p) s)
    (ks : am_mul Q e o k s y) : rc_count Q e o s ∧ Within Q e o x y := by
  have hl := count_mul w ht hv tv
  have hu := rc_succ (count_one w) two
  have hk := count_add w hu hu four
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  have pos : ∀ q c z, rc_count Q e o q → rc_count Q e o c →
      BYzSum Q e o p (fun d y => BYzSum Q e o p (BZaPower Q e o p q c d) y) z →
      rc_count Q e o z := by
    intro q c z hq hc scan
    exact bza_count w (fun _ _ hd => bza_count w (fun _ _ he =>
      bza_power_count w hp (.inl hq) (.inl hc) (.inl hd) (.inl he))) scan
  have each := fun q hq => fun c z hc => pos q c z hq hc
  have counts : ∀ q s, rc_count Q e o q → (fun q s => BYzSum Q e o p
      (fun c z => BYzSum Q e o p (fun d y => BYzSum Q e o p (BZaPower Q e o p q c d) y) z) s) q s → rc_count Q e o s :=
    fun q _ hq row => bza_count w (each q hq) row
  refine ⟨bza_count w counts read,bza_rest_cost w hp.1 hk (count_mul w hp.1 hl pl) ht te tj
    (bza_outer w hp (bza_power w hp)) counts ?_ read ks⟩
  intro q s y hq qp nq scan cost
  have rows := bza_last w hp (bza_fold w hp (bza_fold w hp (bza_power w hp))) ho ho (.inl hq)
  refine bza_all_cost w hp.1 hk hl pl rows (each q hq) ?_ scan cost
  exact fun _ _ _ hc _ => bza_pay w hp hA hB na two three four ng hq qp nq
    hc initial aa bb hv ht te tv

#print axioms bza_pay
#print axioms bza_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
