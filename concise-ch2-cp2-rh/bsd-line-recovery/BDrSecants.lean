import BCuLine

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Read both signs at the first abscissa. Equal third abscissas
    would make one of the original ordinates zero. -/
theorem bdr_secants (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (ne : ¬ SameRow Q x u) (ny : ¬ SameRow Q y o) (nv : ¬ SameRow Q v o) :
    ∃ z t, ¬ SameRow Q z t ∧ BULine Q e o A B x u z ∧ BULine Q e o A B x u t := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨Y,yY⟩ := grp.reversible.onto y o
  obtain ⟨z,_,_,_,first⟩ := bcu_secant w hA hB pt other ne
  obtain ⟨t,_,_,_,second⟩ := bcu_secant w hA hB (bcu_reverse w pt yY) other ne
  refine ⟨z,t,?_,(bcu_lines w first).1,(bcu_lines w second).1⟩
  intro zt
  obtain ⟨_,_,_,_,_,lx,lu,_,_,_,xu,lz,mm⟩ := first
  obtain ⟨_,_,_,_,_,Lx,Lu,_,_,_,XU,LZ,MM⟩ := second
  obtain ⟨g,xg⟩ := grp.reversible.onto x u
  obtain ⟨p,yp⟩ := grp.reversible.onto y v
  obtain ⟨q,Yq⟩ := grp.reversible.onto Y v
  have mp := bp_line_gap w lx lu xg yp
  have Mq := bp_line_gap w Lx Lu xg Yq
  have tb := grp.single ((ag_rows w (grp.single xu XU) zt am_refl).mp lz) LZ
  rcases rr_square_split w (am_move w mm am_refl am_refl tb) MM with eq|opp
  · have pq := am_congr w mp Mq eq am_refl
    have ey := grp.cancel ((ag_rows w pq am_refl am_refl).mp (an_swap w yp)) (an_swap w Yq) am_refl
    exact ny (ri_half_unique w ((ag_rows w am_refl (am_rev ey) am_refl).mp yY) (zero o).1 am_refl)
  have pq := ad_right w grp opp mp Mq am_zero_left
  exact nv (ri_half_unique w (bp_grid w yY pq (zero o).1 yp Yq) (zero o).1 am_refl)

#print axioms bdr_secants
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
