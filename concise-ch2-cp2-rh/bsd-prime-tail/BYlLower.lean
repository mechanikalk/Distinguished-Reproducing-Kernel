import BYlStart
import BYjSparse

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

/-- An eventual bound with coefficient k+1 improves to k at the same
    magnification m. The discarded prefix is paid for by prime sparsity. -/
theorem byl_lower (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p a)
    (am : am_mul Q e o a m j) (hb : rc_count Q e o b)
    (late : ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G j n)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ki : IntrinsicSum Q k e i)
    (old : BEAfter Q e o G m i) : BEAfter Q e o G m k := by
  obtain ⟨l,hl,after⟩ := old
  obtain ⟨c,hc,early⟩ := byl_initial w data hm hl
  have hp := rc_succ (count_one w) two
  obtain ⟨d,hd,ac⟩ := cd_mul w (count_mul w hp hp four) hc
  obtain ⟨t,ht,sparse⟩ := byj_sparse w hd
  obtain ⟨z,hz,both⟩ := bb_middle_after w hb ht
  refine ⟨z,hz,?_⟩
  intro n x hn nn zn obs
  obtain ⟨bn,tn,_⟩ := both n zn
  refine byl_step w data hm hc hk nk ki two four am ac hn nn
    (fun _ _ => sparse n _ _ hn tn) ?_ (late n hn nn bn) obs
  intro y u hy ny _ read
  obtain ⟨v,hv,yv|lv⟩ := rc_distance w hy hl
  · exact .inr (early y u hy ny ⟨v,hv,yv⟩ read)
  exact .inl (after y u hy ny ⟨v,hv,lv⟩ read)

/-- One retained-sum test at 4m implies the full test at m.
    The starting bound, intermediate coefficients and early allowances
    are all obtained in the proof. -/
theorem byl_limit (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p a)
    (am : am_mul Q e o a m j) (hb : rc_count Q e o b)
    (late : ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G j n) :
    BEAfter Q e o G m e := by
  obtain ⟨k,hk,nk,all⟩ := byl_start w data hm two four am hb late
  have cap : BEAfter Q e o G m k :=
    ⟨o,rc_null am_refl,fun n u hn nn _ => all n u hn nn⟩
  obtain ⟨d,hd,dk⟩ := (rc_cases hk).resolve_left nk
  refine rc_induct hd (fun l => ∀ s, IntrinsicSum Q l e s →
    BEAfter Q e o G m s → BEAfter Q e o G m e) ?_ ?_ k dk cap
  · rintro l lo s ls ⟨z,hz,old⟩
    have se := am_rev ((rc_add_zero w lo).mp (an_swap w ls))
    exact ⟨z,hz,fun n u hn nn zn read =>
      be_more w hn ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr se⟩ (old n u hn nn zn read)⟩
  intro l s hl prev ls t st bound
  exact prev s ls (byl_lower w data hm two four am hb late (rc_succ hl ls) (roc_live w hl ls) st bound)

#print axioms byl_lower
#print axioms byl_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
