import BYyChange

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

/-- Zero copies identify the two values at every endpoint. The
    square comparison of the marked values then tests fading for
    the original coefficient, before the extra prime omission. -/
theorem byy_same (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) k H)
    (copies : BYyCopies Q e o A B p k F G H q) (zero : SameRow Q q o) :
    (∀ n u v, rc_count Q e o n → ¬ SameRow Q n o →
      BMvRead Q e o A B p k F G n u → BOTotal Q e o H n v → SameRow Q u v) ∧
    (BYySmall Q e o (BMvRead Q e o A B p k F G) ↔
      BOFades Q e o (BUCoeff Q e o A B h) k) := by
  have same : ∀ n u v, rc_count Q e o n → ¬ SameRow Q n o →
      BMvRead Q e o A B p k F G n u → BOTotal Q e o H n v → SameRow Q u v := by
    intro n u v hn nn read total
    obtain ⟨δ,vd⟩ := (an_group w).reversible.onto v u
    obtain ⟨_,_,qy⟩ := (copies n δ hn nn).mp ⟨u,v,read,total,vd⟩
    exact am_rev ((rc_add_zero w ((am_zero w qy).mpr (.inl zero))).mp vd)
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨_,_,_,_,out,_⟩ := bmv_filter w hA hB mask path hp keep ph right
  have omitted := be_omit w hA hB mask hp.1 hp.2.1 ph right
  refine ⟨same,?_⟩
  constructor
  · intro small
    apply omitted.mpr
    intro m hm nm
    obtain ⟨b,hb,late⟩ := small m hm nm
    refine ⟨b,hb,?_⟩
    intro n v y z hn nn bn total mv nz
    obtain ⟨s,atp⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
    obtain ⟨δ,qs,_⟩ := am_total w (cd_axis w (rc_null zero)) s
    obtain ⟨u,_,read,_⟩ := (copies n δ hn nn).mpr ⟨s,atp,qs⟩
    have uv := same n u v hn nn read total
    exact late n u y z hn nn bn read (am_move w mv am_refl (am_rev uv) am_refl) nz
  intro fades m hm nm
  obtain ⟨b,hb,late⟩ := omitted.mp fades m hm nm
  refine ⟨b,hb,?_⟩
  intro n u y z hn nn bn read mu nz
  obtain ⟨v,total⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  have uv := same n u v hn nn read total
  exact late n v y z hn nn bn total (am_move w mu am_refl uv am_refl) nz

#print axioms byy_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
