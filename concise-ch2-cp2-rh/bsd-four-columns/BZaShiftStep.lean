import BZaShiftBase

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

/-- At a single multiplication and addition, carry the factor i−z
    from one partial reading to the next. The coefficient changes
    from d to b by subtracting c times z. -/
theorem bza_shift_step (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (hs : Whole Q e o s)
    (zs : IntrinsicSum Q z s i)
    (li : am_mul Q e o l i m) (ls : am_mul Q e o l s q)
    (mc : IntrinsicSum Q m c n) (qc : IntrinsicSum Q q c h)
    (hp : am_mul Q e o h i p) (cz : am_mul Q e o c z x)
    (xb : IntrinsicSum Q x b d) (pb : IntrinsicSum Q p b y)
    (ns : am_mul Q e o n s a) : IntrinsicSum Q a d y := by
  have grp := an_group w
  obtain ⟨_,ci,_⟩ := am_total w (ad_axis w cz) i
  obtain ⟨_,cs,_⟩ := am_total w (ad_axis w cz) s
  obtain ⟨_,ms,_⟩ := am_total w (am_closed w li (cd_axis w hi)) s
  obtain ⟨_,is',_⟩ := am_total w (cd_axis w hi) s
  have qi := am_compose w ls (aq_comm w is' (am_star_axis w (whole_real w hs)))
    (bhc_assoc w li is' ms)
  have ax := defect_assoc w (ad_right w grp mc ms cs ns)
    (an_swap w (ag_distrib w zs cz cs ci)) (ad_right w grp qc qi ci hp)
  exact az_rotate w ax xb pb

/-- Introduce one coefficient before looking at any abscissa. -/
theorem bza_shift_coeff (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hx : rc_count Q e o x) :
    ∃ c d, Whole Q e o c ∧ am_mul Q e o a x d ∧ IntrinsicSum Q d c b := by
  obtain ⟨d,ax,_⟩ := am_total w (am_star_axis w (whole_real w ha)) x
  obtain ⟨c,dc⟩ := (an_group w).reversible.onto d b
  exact ⟨c,d,bpo_diff w hb (whole_mul w ha (.inl hx) ax) (an_swap w dc),ax,dc⟩

#print axioms bza_shift_step
#print axioms bza_shift_coeff

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
