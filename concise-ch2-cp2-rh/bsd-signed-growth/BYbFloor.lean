import BYbDouble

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

/-- The signed reading dominates k times the successor square
    from J on, unless we have exhibited the requested endpoint. -/
def BYbFloor (Q : X → X → Prop) (e o : X) (F : X → X → Prop)
    (z J k : X) (R₀ : Prop) : Prop :=
  ∀ n v x u r y, rc_count Q e o n → Within Q e o J n → IntrinsicSum Q n e v →
    BOTotal Q e o F n x → am_mul Q e o v v u → am_mul Q e o k u r →
    am_mul Q e o z x y → Within Q e o r y ∨ R₀

theorem byb_past (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (Jb : IntrinsicSum Q J e b)
    (old : ∀ i, rc_count Q e o i → Smaller Q e o i n →
      ∀ v x u r y, Within Q e o J i → IntrinsicSum Q i e v →
        BOTotal Q e o F i x → am_mul Q e o v v u → am_mul Q e o k u r →
        am_mul Q e o z x y → Within Q e o r y ∨ R₀) :
    BYbRate Q e o F e z k b n R₀ := by
  intro j i v x u r y _ bj hi _ iv ej vn read vv ku zx
  have jv := am_congr w am_one_left ej am_refl am_refl
  have Ji := be_skip w Jb iv (within_trans w bj
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr jv⟩)
  exact old i hi (bh_up w ⟨e,count_one w,am_one_live w,iv⟩ vn) v x u r y Ji iv read vv ku zx

/-- Seed the first finite segment using its own final square.
    Every later cut only reads strictly earlier cuts. -/
theorem byb_floor (w : rw_marked Q e o f M D P) {R₀ : Prop}
    (hβ : rc_count Q e o β) (nβ : ¬ SameRow Q β o)
    (βb : IntrinsicSum Q β e b) (ha : rc_count Q e o a)
    (db : am_mul Q e o d b a) (aa : am_mul Q e o a a γ)
    (unit : ∀ n x y, rc_count Q e o n → Within Q e o β n →
      BOTotal Q e o F n x → am_mul Q e o z x y → Within Q e o γ y ∨ R₀)
    (step : BYbDouble Q e o F d z β R₀) :
    BYbFloor Q e o F z β e R₀ := by
  intro n v x u r y hn
  refine row_count_descent w (fun i => ∀ v x u r y, Within Q e o β i →
    IntrinsicSum Q i e v → BOTotal Q e o F i x → am_mul Q e o v v u →
    am_mul Q e o e u r → am_mul Q e o z x y → Within Q e o r y ∨ R₀) ?_ hn v x u r y
  intro n hn ih v x u r y βn nv read vv eu zx
  have hv := rc_succ hn nv
  have hr := count_mul w (count_one w) (count_mul w hv hv vv) eu
  rcases bsp_compare w ha (.inl hn) with an|⟨j,hj,nj,add⟩
  · obtain ⟨g,rr⟩ := (an_group w).reversible.toProbeSum.total r r
    rcases step β b a n v e x u r y g hβ nβ (bo_inside w) βb db hn an nv
      (count_one w) read vv eu zx rr (byb_past w βb ih) with le|done
    · exact .inl (within_trans w ⟨r,hr,rr⟩ le)
    exact .inr done
  have va := bds_harmonic_add w (bo_inside w) (be_pos w hj nj) nv add
  have vvr := am_move w vv am_refl am_refl (am_congr w am_one_left eu am_refl am_refl)
  rcases unit n x y hn βn read zx with le|done
  · exact .inl (within_trans w (be_both w hv ha va vvr aa) le)
  exact .inr done

#print axioms BYbFloor
#print axioms byb_past
#print axioms byb_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
