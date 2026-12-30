import BYqModel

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

/-- The slope increment h from m to a also takes b to n.
    The corresponding square increments differ by two copies of
    h g = x − r. The three chord sums therefore force n² = x + i + k. -/
theorem byr_slope (w : rw_marked Q e o f M D P)
    (line : BCuChord Q e o A B x u y v z t m d)
    (left : BCuChord Q e o A B r ρ y v i j a c)
    (right : BCuChord Q e o A B r σ z t k l b q)
    (mh : IntrinsicSum Q m h a) (mg : IntrinsicSum Q m g b)
    (rX : IntrinsicSum Q r ξ x) (prod : am_mul Q e o h g ξ)
    (ag : IntrinsicSum Q a g n) :
    ∃ s t, IntrinsicSum Q x i s ∧ IntrinsicSum Q s k t ∧ am_mul Q e o n n t := by
  obtain ⟨_,_,_,_,_,_,_,_,α,β,xy,xyz,mm⟩ := line
  obtain ⟨_,_,_,_,_,_,_,_,γ,δ,ry,ryi,aa⟩ := left
  obtain ⟨_,_,_,_,_,_,_,_,η,θ,rz,rzk,bb⟩ := right
  have plus := (an_group w).reversible.toProbeSum.total
  have bh := bp_swap w mh ag mg
  have rh := ad_axis w prod
  obtain ⟨T₀,nn,_⟩ := am_total w (an_sum_axis w (ad_axis w bb) rh bh) n
  obtain ⟨φ,ma⟩ := plus m a
  obtain ⟨ψ,bn⟩ := plus b n
  obtain ⟨ω,gg⟩ := plus g g
  obtain ⟨U₀,hu,_⟩ := am_total w rh φ
  obtain ⟨V₀,hv,_⟩ := am_total w rh ψ
  obtain ⟨W₀,hw,_⟩ := am_total w rh ω
  have xx := ag_distrib w gg prod prod hw
  have total := ag_distrib w (raq_medial w mg ag ma gg bn) hu hw hv
  have old := bp_square_gap w mm aa ma mh hu
  have next := bp_square_gap w bb nn bn bh hv
  -- Cancel y in the first two chord sums, then r, to obtain i = z + U₀ + ξ.
  obtain ⟨D₀,zu⟩ := plus z U₀
  obtain ⟨R₀,ri⟩ := plus r i
  have top := az_difference w (az_rotate w xyz zu old)
    (az_rotate w (an_swap w ry) ri ryi) (an_swap w xy)
  have gap := az_difference w (an_swap w top) ri rX
  -- Use the two copies of ξ in V₀ to read x and i together.
  obtain ⟨E₀,ux⟩ := plus U₀ ξ
  obtain ⟨S₀,xi⟩ := plus x i
  have key := raq_medial w rX (az_rotate w zu ux gap) rz
    (an_swap w (defect_assoc w ux xx total)) xi
  exact ⟨S₀,T₀,xi,bp_swap w rzk next key,nn⟩

#print axioms byr_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
