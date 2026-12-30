import BYfAt
import BMoCost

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

/-- Only surviving nonunit spacings contribute. Count them against
    the old omission t, even after covering all spacings through t. -/
theorem byf_charge (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (two : IntrinsicSum Q e e δ) (pow : rpow_at Q e o δ ι p)
    (jl : IntrinsicSum Q ι δ φ) (lu : IntrinsicSum Q φ e υ)
    (pp : IntrinsicSum Q p p β) (lk : am_mul Q e o φ k ξ)
    (ug' : am_mul Q e o υ ξ θ) (cp : am_mul Q e o c p η)
    (hn : rc_count Q e o n) (cover : BACovers Q e o r h) (th : CountDvd Q e o t h)
    (mp : am_mul Q e o m p α) (an' : Within Q e o α n)
    (mb : am_mul Q e o m β γ) (ng : Within Q e o n γ)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (term : BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n m u)
    (entry : BSpRough Q e o t (BAOnes Q e) m v)
    (cn : am_mul Q e o η n l) (ku : am_mul Q e o θ u x) (lv : am_mul Q e o l v y) :
    BYfHigh Q e o F r n k c ∨ Within Q e o x y := by
  have hc' := count_mul w hc (bmo_count w (rc_succ (count_one w) two) pow) cp
  have hv : rc_count Q e o v := by
    rcases entry with ⟨_,vo⟩|⟨_,ve⟩
    · exact rc_null vo
    exact count_move w (count_one w) (am_rev ve)
  have blank : SameRow Q u o → Within Q e o x y := fun uo =>
    ⟨y,count_mul w (count_mul w hc' hn cn) hv lv,
      an_swap w ((rc_add_zero w ((am_zero w ku).mpr (.inr uo))).mpr am_refl)⟩
  rcases term with ⟨_,uo⟩|⟨ne,a,b,ma,read,ab⟩
  · exact .inr (blank uo)
  rcases ma with ⟨_,ao⟩|⟨keep,ae⟩
  · exact .inr (blank ((am_zero w ab).mpr (.inl ao)))
  have ve := (entry.resolve_left (fun a => a.1 (fun i hi im it => keep i hi im (cd_trans w it th)))).2
  have ub := am_congr w ab am_one_left ae am_refl
  have yl := am_congr w lv (am_one_right w (ad_axis w lv)) am_refl ve
  exact byf_at w data hk hc hr two pow jl lu pp lk ug' cp hn hm nm (bds_beyond w hr cover hm nm ne keep)
    mp an' mb ng read (am_move w ku am_refl ub am_refl) (am_move w cn am_refl am_refl (am_rev yl))

#print axioms byf_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
