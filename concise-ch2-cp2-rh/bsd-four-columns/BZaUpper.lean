import BZaSpread
import BZaUnpaired
import BZaPairs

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

/-- Even for repeated labels each signed factor fits in one unit. -/
theorem bza_unit (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hz : rc_count Q e o z) (hi : rc_count Q e o i)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (read : BZaFour Q e o p x y z i a b c d v) : Box Q e o v e := by
  obtain ⟨_,_,⟨_,_,lx,ly,xy⟩,⟨_,_,lz,li,zi⟩,prod⟩ := read
  have each : ∀ {j r}, rc_count Q e o j → BZaCell Q e o p a b c d j r → Box Q e o r e :=
    fun hj => bza_cell_box w hp (.inl ha) (.inl hb) (.inl hc) (.inl hd) hj
  exact bq_box_mul w (bq_box_mul w (each hx lx) (each hy ly) xy am_one_left)
    (bq_box_mul w (each hz lz) (each hi li) zi am_one_left) prod am_one_left

theorem bza_size (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hz : rc_count Q e o z) (hi : rc_count Q e o i)
    (pp : am_mul Q e o p p j) (pj : am_mul Q e o p j c) (pc : am_mul Q e o p c r)
    (read : BZaSum Q e o p (BZaFour Q e o p x y z i) a) : Box Q e o a r := by
  have hj := count_mul w hp.1 hp.1 pp
  refine bza_pairs_bound w (count_mul w hp.1 hj pj) pc ?_ read
  intro l s hl _ first
  refine bza_pairs_bound w hj pj ?_ first
  intro m t hm _ second
  refine bza_pairs_bound w hp.1 pp ?_ second
  intro n u hn _ third
  refine bza_pairs_bound w (count_one w) (am_one_right w (cd_axis w hp.1)) ?_ third
  exact fun _ _ hd _ => bza_unit w hp hx hy hz hi hl hm hn hd

/-- Over the complete four-entry grid the sum of fourth powers is
    at most 3p⁶. A singleton abscissa contributes exactly zero. -/
theorem bza_upper (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e g)
    (pp : am_mul Q e o p p i) (pi : am_mul Q e o p i c) (pc : am_mul Q e o p c r)
    (pr : am_mul Q e o p r x) (xy : am_mul Q e o p x y) (vs : am_mul Q e o g y n)
    (read : BZaSum Q e o p (BZaPower Q e o p) s) : Within Q e o s n := by
  have hc := count_mul w hp.1 (count_mul w hp.1 hp.1 pp) pi
  refine bk_upper w (bza_pairs w hp (count_mul w hp.1 hc pc) two three pr xy vs ?_
    (bza_spread w hp read))
  intro a b d j z ha ap hb bp hd dp hj jp grid
  exact ⟨bza_size w hp ha hb hd hj pp pi pc grid,
    fun miss => bza_unpaired w hp ha ap hb bp hd dp hj jp miss grid⟩

#print axioms bza_unit
#print axioms bza_size
#print axioms bza_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
