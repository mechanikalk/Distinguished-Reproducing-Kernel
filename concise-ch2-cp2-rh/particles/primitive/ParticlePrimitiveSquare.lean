import ParticlePrimitiveReverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Test the sum of the two inputs. The two diagonal terms vanish,
    leaving a skew relation on the two mixed comparisons. -/
theorem particle_reverse_skew (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R')
    (cells : ∀ x y, R' x y → K x y e ∧ L x y e) :
    ∀ x y u v a b, R' x u → R' y v → ap_value Q e o x v a →
      ap_value Q e o y u b → IntrinsicSum Q a b o := by
  have add : (∀ {x y z u v p}, R' x u → R' y v → R' z p →
      IntrinsicSum Q x y z → IntrinsicSum Q u v p) := (particle_reverse_linear w kc lp rev).1
  have total := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have perp := fun x y h => (particle_unit_cells w kc lp).mp (cells x y h)
  intro x y u v a b xu yv xv yu
  obtain ⟨z,xy⟩ := total x y
  obtain ⟨p,zp⟩ := rev.1 z
  have uv := add xu yv zp xy
  have xp := ah_add_right w (perp x u xu) xv uv (zero a).1
  have yp := ah_add_right w yu (perp y v yv) uv (zero b).2
  obtain ⟨c,ab⟩ := total a b
  have co := ap_unique w (ap_add w xp yp xy ab) (perp z p zp)
  exact (ag_rows w am_refl am_refl co).mp ab

/-- For simultaneous reversal, the two unit cells are equivalent to
    sign reversal on the second application. -/
theorem particle_reverse_square (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R') :
    (∀ x y, R' x y → K x y e ∧ L x y e) ↔
    ∀ x u v, R' x u → R' u v → IntrinsicSum Q x v o := by
  have flip : ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  constructor
  · intro cells x u v xu uv
    obtain ⟨y,xv⟩ := (an_group w).reversible.toProbeSum.total x v
    obtain ⟨p,yp⟩ := rev.1 y
    obtain ⟨a,yx,_⟩ := ap_total w y x
    obtain ⟨b,yv,_⟩ := ap_total w y v
    have ab := particle_reverse_skew w kc lp rev cells u y v p a b uv yp ((flip yp xu a).mp yx) yv
    have yo := (ah_anisotropic w (ah_add_right w yx yv xv ab)).mp am_refl
    exact (ag_rows w am_refl am_refl yo).mp xv
  intro square x u xu
  obtain ⟨v,uv⟩ := rev.1 u
  obtain ⟨a,h,_⟩ := ap_total w x u
  obtain ⟨b,ab,_⟩ := (an_group w).inverse a
  have va := (flip xu uv a).mp h
  have vb := hs_negate_pair w (square x u v xu uv) ab h
  have aa := (ag_rows w am_refl (ap_unique w vb va) am_refl).mp ab
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ao := ri_half_unique w aa (zero o).1 am_refl
  exact (particle_unit_cells w kc lp).mpr (ap_compat w h am_refl am_refl ao)

theorem particle_reverse_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R')
    (cells : ∀ x y, R' x y → K x y e ∧ L x y e) :
    ∀ x u v p q, R' x u → R' u v → R' v p → R' p q →
      SameRow Q q x ∧ (SameRow Q v x ↔ SameRow Q x o) := by
  have square := (particle_reverse_square w kc lp rev).mp cells
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  intro x u v p q xu uv vp pq
  have xv := square x u v xu uv
  have vq := square v p q vp pq
  refine ⟨an_unique w vq (an_swap w xv),?_⟩
  constructor
  · intro vx
    exact ri_half_unique w ((ag_rows w am_refl vx am_refl).mp xv) (zero o).1 am_refl
  intro xo
  exact am_trans ((rc_add_zero w xo).mp (an_swap w xv)) (am_rev xo)

theorem particle_reverse_turn (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R') :
    ∀ i x y u v p, Turn Q e o i → R' x u → R' y v →
      am_mul Q e o i x y → am_mul Q e o i u p → IntrinsicSum Q p v o := by
  intro i x y u v p turn xu yv ix ip
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w turn)
  have ju := (particle_reverse_linear w kc lp rev).2 xu yv ij ix
  exact ad_right w (an_group w) (turn_star w turn ij).1 ip ju am_zero_left

#print axioms particle_reverse_skew
#print axioms particle_reverse_square
#print axioms particle_reverse_cycle
#print axioms particle_reverse_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
