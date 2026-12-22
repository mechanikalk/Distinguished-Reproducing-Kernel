import ParticleFactorMotion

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

/-- Exchange with reciprocal multipliers squares to the identity on
    the first factor. The two consecutive return sums would give
    1 + 1 = h and h + h = 1 there, contrary to liveness of three. -/
theorem particle_factor_exchange (w : rw_marked Q e o f M D₀ P)
    (unit : ap_value Q e o u u e) (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ck : TableAction K R') (cycle : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y)
    (ab : am_mul Q e o a b e)
    (fg : ∀ x y i j, R' x y → F' x i → G' y j → am_mul Q e o a i j)
    (gf : ∀ x y i j, R' x y → G' x i → F' y j → am_mul Q e o b i j) : False := by
  have twice : ∀ x y z c, R' x y → R' y z → F' x c → ap_value Q e o z u c := by
    intro x y z c xy yz fc
    obtain ⟨d,gd⟩ := particle_factor_total w second y
    obtain ⟨m,fm⟩ := particle_factor_total w first z
    have cm := am_compose w (am_reverse w ab) (fg x y c d xy fc gd) (gf y z d m yz gd fm)
    exact ap_compat w ((first z m).mp fm) am_refl am_refl (am_congr w cm am_one_left am_refl am_refl)
  obtain ⟨y,uy⟩ := ck.total u
  obtain ⟨z,yz⟩ := ck.total y
  obtain ⟨t,zt⟩ := ck.total z
  have zu := twice u y z e uy yz ((first u e).mpr unit)
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  obtain ⟨h,ee⟩ := add e e
  have yu := ap_add w unit zu (cycle u y z uy yz) ee
  have tu := twice y z t h yz zt ((first y h).mpr yu)
  obtain ⟨k,hh⟩ := add h h
  have ke := ap_unique w (ap_add w yu tu (cycle y z t yz zt) hh) zu
  obtain ⟨s,he⟩ := add h e
  have es := az_rotate w ee (an_swap w he) ((ag_rows w am_refl am_refl ke).mp hh)
  exact roc_live w (rc_succ (count_one w) ee) he
    (law.cancel es (law.reversible.toProbeSum.zero (ra_origin w) e).2 am_refl)

#print axioms particle_factor_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
