import ParticleMetricReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A section and its two images add to three times its
    measured mean times the mixed product on the entire plane. -/
theorem particle_tripod_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (mean : CyclicMean Q e o t x y z H' h) (scale : am_mul Q e o t h k) (rk : Aligned Q e k)
    (ih : SectionMove R' I' H') :
    ∃ J', PowerSpace Q e o K r J' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J' ∧
      Equivalent (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o k D') := by
  have space := particle_power_space w kc lp r
  obtain ⟨J',pj,pull⟩ := particle_space_pull space ck cl pi
  obtain ⟨lx,ly,lz⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz ph
    (I':=I') (fun _ _ _ uv => ih uv _)
  obtain ⟨mx,my,mz⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pi pull
  obtain ⟨a,b,c,d,v,hx,hy,hz,bc,sum,th⟩ := mean
  have te := am_move w (am_one_right w rk) am_refl am_refl (am_congr w scale th am_refl am_refl)
  have ix := (lx b).mpr hy
  have iy := (ly c).mpr hz
  have iz := (lz a).mpr hx
  have jx := (mx c).mpr iy
  have jy := (my a).mpr iz
  have jz := (mz b).mpr ix
  refine ⟨J',pj,(fun {_ _} uv h => pull _ _ h uv),
    particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique ph pj hx hy hz jy jz jx,?_⟩
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,ca⟩ := add c a
  obtain ⟨l,ab⟩ := add a b
  have bca := az_rotate w bc ca (an_swap w sum)
  have cab := az_rotate w ca ab (an_swap w bca)
  exact unique _ _ v v v (space.2.1.2 _ _ ph (space.2.1.2 _ _ pi pj))
    (space.2.1.1 k _ rk pd)
    ⟨a,d,hx,⟨b,c,ix,jx,bc⟩,sum⟩ ⟨b,u,hy,⟨c,a,iy,jy,ca⟩,bca⟩
    ⟨c,l,hz,⟨a,b,iz,jz,ab⟩,cab⟩ ⟨e,dx,te⟩ ⟨e,dy,te⟩ ⟨e,dz,te⟩

#print axioms particle_tripod_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
