import ParticleMetricAxis
import ParticleMetricPositive
import ParticleMetricSeparation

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

/-- If all three coefficients vanish then the section is zero
    everywhere. -/
theorem particle_metric_blank (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ph : PowerSpace Q e o K r H') (hx : H' x o) (hy : H' y o) (hz : H' z o) :
    ∀ u, H' u o := by
  have zero := (particle_power_space w kc lp r).2.1.1 o H' (am_null w) ph
  have eq := unique _ _ o o o ph zero hx hy hz
    ⟨o,hx,am_zero_left⟩ ⟨o,hy,am_zero_left⟩ ⟨o,hz,am_zero_left⟩
  intro u
  obtain ⟨a,ua⟩ := (particle_span w kc two three ph.1 u).1
  exact (eq u o).mpr ⟨a,ua,am_zero_left⟩

/-- Positivity follows from reproduction. Each probe reads a common
    contribution plus the positive multiple of one pairing. -/
theorem particle_metric_definite (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (tt : am_mul Q e o t t p) (tl : IntrinsicSum Q p t l)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (ca : QuadraticColumn Q e o K r x A') (cb : QuadraticColumn Q e o K r y B')
    (cc : QuadraticColumn Q e o K r z C')
    (ax : A' x l) (ay : A' y t) (az : A' z t)
    (bx : B' x t) (by' : B' y l) (bz : B' z t)
    (cx : C' x t) (cy : C' y t) (cz : C' z l)
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V') (pw : PowerSpace Q e o K r W')
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e)
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (total : Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) D')
    (synth : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') :
    ∀ H', PowerSpace Q e o K r H' →
      ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
        (SameRow Q a o ↔ ∀ x, H' x o) := by
  intro H' ph
  obtain ⟨m,hd⟩ := all H' D' ph pd
  have vs := (particle_power_space w kc lp r).2.1.2 V' W' pv pw
  have rev : Equivalent D' (SectionAdd Q U' (SectionAdd Q V' W')) :=
    fun x z => (total x z).symm
  obtain ⟨a,i,hu,hi,sum⟩ := particle_metric_right_sum w kc pu.1 vs.1 (particle_metric_right_move rev hd)
  obtain ⟨b,c,hv,hw,bc⟩ := particle_metric_right_sum w kc pv.1 pw.1 hi
  obtain ⟨A,uh⟩ := all U' H' pu ph
  obtain ⟨B,vh⟩ := all V' H' pv ph
  obtain ⟨C,wh⟩ := all W' H' pw ph
  have sa := particle_metric_hermitian w kc lp two three hu uh
  have sb := particle_metric_hermitian w kc lp two three hv vh
  have sc := particle_metric_hermitian w kc lp two three hw wh
  have rt := ad_axis w tt
  have rp := am_closed w tt rt
  obtain ⟨n,tm,_⟩ := am_total w rt m
  obtain ⟨d,pa,_⟩ := am_total w rp a
  obtain ⟨h,pb,_⟩ := am_total w rp b
  obtain ⟨k,pc,_⟩ := am_total w rp c
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨X₁,dn⟩ := add d n
  obtain ⟨Y,hn⟩ := add h n
  obtain ⟨Z,kn⟩ := add k n
  have hx := particle_metric_axis_value w kc lp two three all ph tt tl unique
    ca ax ay az pu ux uy uz pd dx dy dz hu hd pa tm dn
  have hy := particle_metric_axis_value w kc lp two three all ph tt tl
    (x:=y) (y:=z) (z:=x)
    (fun H J a b c h j ha hb hc ja jb jc => unique H J c a b h j hc ha hb jc ja jb)
    cb by' bz bx pv vy vz vx pd dy dz dx hv hd pb tm hn
  have hz := particle_metric_axis_value w kc lp two three all ph tt tl
    (x:=z) (y:=x) (z:=y)
    (fun H J a b c h j ha hb hc ja jb jc => unique H J b c a h j hb hc ha jb jc ja)
    cc cz cx cy pw wz wx wy pd dz dx dy hw hd pc tm kn
  obtain ⟨u,xa,_⟩ := am_total w (particle_section_aligned w kc ph.1 hx) A
  obtain ⟨v,yb,_⟩ := am_total w (particle_section_aligned w kc ph.1 hy) B
  obtain ⟨q,zc,_⟩ := am_total w (particle_section_aligned w kc ph.1 hz) C
  obtain ⟨l,vq⟩ := add v q
  obtain ⟨s,us⟩ := add u l
  have ss := particle_metric_expansion w kc two three ph hx hy hz synth uh vh wh xa yb zc vq us
  obtain ⟨pos,none⟩ := particle_metric_positive w two three tt sa sb sc bc sum tm pa pb pc dn hn kn xa yb zc vq us
  refine ⟨s,ss,pos,?_,?_⟩
  · intro so
    obtain ⟨ao,bo,co⟩ := none so
    have io := am_trans (am_rev ((rc_add_zero w co).mp bc)) bo
    have mo := am_trans (am_rev ((rc_add_zero w io).mp sum)) ao
    have no := (am_zero w tm).mpr (.inr mo)
    have xo := am_trans (am_rev ((rc_add_zero w no).mp dn)) ((am_zero w pa).mpr (.inr ao))
    have yo := am_trans (am_rev ((rc_add_zero w no).mp hn)) ((am_zero w pb).mpr (.inr bo))
    have zo := am_trans (am_rev ((rc_add_zero w no).mp kn)) ((am_zero w pc).mpr (.inr co))
    exact particle_metric_blank w kc lp two three unique ph
      (particle_section_rows w kc ph.1 hx xo) (particle_section_rows w kc ph.1 hy yo)
      (particle_section_rows w kc ph.1 hz zo)
  intro blank
  exact particle_metric_single w kc lp two three all ph ss
    ((particle_metric_separation w kc lp two three all ph).mpr blank H' ph)

#print axioms particle_metric_blank
#print axioms particle_metric_definite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
