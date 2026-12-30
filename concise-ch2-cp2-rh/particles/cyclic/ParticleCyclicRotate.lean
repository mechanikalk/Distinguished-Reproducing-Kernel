import ParticleCyclicStep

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

/-- Once three probes determine the section, rotating the measured
    triple is sufficient for moving its entire graph. -/
theorem particle_cyclic_move (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (ha : H' x a) (hb : H' y b) (hc : H' z c)
    (ia : I' y a) (ib : I' z b) (ic : I' x c) : SectionMove R' H' I' := by
  obtain ⟨J',pj,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl pi
  obtain ⟨l,m,n⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pi pull
  have eq := unique H' J' a b c ph pj ha hb hc ((l a).mpr ia) ((m b).mpr ib) ((n c).mpr ic)
  intro u v uv d
  exact (eq u d).trans (pull u v d uv)

/-- Construct the other two responses by moving the first one.
    Equality after the third step is proved at every input. -/
theorem particle_cyclic_rotate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pu : PowerSpace Q e o K r U') (ux : U' x e) (uy : U' y o) (uz : U' z o) :
    ∃ V' W', PowerSpace Q e o K r V' ∧ PowerSpace Q e o K r W' ∧
      V' x o ∧ V' y e ∧ V' z o ∧ W' x o ∧ W' y o ∧ W' z e ∧
      SectionMove R' U' V' ∧ SectionMove R' V' W' ∧ SectionMove R' W' U' := by
  have space := particle_power_space w kc lp r
  obtain ⟨W',pw,pull⟩ := particle_space_pull space ck cl pu
  obtain ⟨l,m,n⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pu pull
  have wx := (l o).mpr uy
  have wy := (m o).mpr uz
  have wz := (n e).mpr ux
  obtain ⟨V',pv,next⟩ := particle_space_pull space ck cl pw
  obtain ⟨a,b,c⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pw next
  have vx := (a o).mpr wy
  have vy := (b e).mpr wz
  have vz := (c o).mpr wx
  exact ⟨V',W',pv,pw,vx,vy,vz,wx,wy,wz,
    particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique pu pv ux uy uz vy vz vx,
    fun {_ _} uv d => next _ _ d uv,fun {_ _} uv d => pull _ _ d uv⟩

/-- A quadratic is fixed by the motion precisely when the three probe
    values agree. -/
theorem particle_cyclic_fixed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ph : PowerSpace Q e o K r H') :
    SectionMove R' H' H' ↔ ∃ a, H' x a ∧ H' y a ∧ H' z a := by
  constructor
  · intro same
    obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 x).1
    have zx := (particle_factor_inverse w kc lp ck dk back z x).mpr xz
    exact ⟨a,ha,(same xy a).mp ha,(same zx a).mpr ha⟩
  rintro ⟨a,hx,hy,hz⟩
  exact particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique ph ph hx hy hz hy hz hx

#print axioms particle_cyclic_move
#print axioms particle_cyclic_rotate
#print axioms particle_cyclic_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
