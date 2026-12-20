import ThermalMassGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The actual products at a common emitted point have least upper
    value Z. Construct one such point at every positive scalar precision,
    even if the two reports choose different representatives. -/
theorem thermal_mass_sup (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T S : X → X → X → X → Prop}
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a)
    (cf : IntrinsicSum Q c c n) (low' : ro_less Q e o n a)
    (first : ModeReading Q e o K L a b X₁ B₁ Z₁) (last : ModeReading Q e o K L a c X₂ B₂ Z₂)
    (p₁ : ro_positive Q e o X₁) (q₁ : ro_positive Q e o B₁) (r₁ : ro_positive Q e o Z₁)
    (p₂ : ro_positive Q e o X₂) (q₂ : ro_positive Q e o B₂) (r₂ : ro_positive Q e o Z₂)
    (zb : IntrinsicSum Q Z₁ B₁ X₁) (zc : IntrinsicSum Q Z₂ B₂ X₂)
    (cover : ChannelCoverage Q e o K L a b T) (rep : ReportsFrom Q e o K L a b X₁ B₁ T)
    (cover' : ChannelCoverage Q e o K L a c S) (rep' : ReportsFrom Q e o K L a c X₂ B₂ S)
    (prod : am_mul Q e o Z₁ Z₂ Z) :
    (∀ v, EmittedProduct Q e o K L a b c T S v → ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
    (∀ h, ro_positive Q e o h → ∃ v g, EmittedProduct Q e o K L a b c T S v ∧
      IntrinsicSum Q v g Z ∧ ro_positive Q e o g ∧ ro_less Q e o g h) ∧
    ∀ t, (∀ v, EmittedProduct Q e o K L a b c T S v → RadialLe Q e o v t) ↔ RadialLe Q e o Z t := by
  have left := fun {z x A} (kx : K z z x) (hit : ShellLossAt Q e o K L a b T x A) =>
    thermal_mass_point w k' l' ca cb nb bd low first q₁ r₁ rep kx hit
  have strict : ∀ v, EmittedProduct Q e o K L a b c T S v →
      ro_positive Q e o v ∧ ro_less Q e o v Z := by
    rintro v ⟨z,x,A,B,kx,one,other,ab⟩
    obtain ⟨pa,az⟩ := left kx one
    obtain ⟨pb,bz⟩ := thermal_mass_point w k' l' ca cc nc cf low' last q₂ r₂ rep' kx other
    exact ⟨ro_times w pa pb ab,thermal_positive_product_lt w pa pb az bz ab prod⟩
  have close : ∀ h, ro_positive Q e o h → ∃ v g, EmittedProduct Q e o K L a b c T S v ∧
      IntrinsicSum Q v g Z ∧ ro_positive Q e o g ∧ ro_less Q e o g h := by
    intro h ph
    obtain ⟨i,sum⟩ := (an_group w).reversible.toProbeSum.total Z₁ Z₂
    obtain ⟨j,pj,ij,_⟩ := thermal_divide w (ro_rise w r₁.1 r₂ sum) ph
    obtain ⟨u,pu,one⟩ := thermal_mass_threshold w k' l' ca cb nb bd low p₁ q₁ r₁ zb cover rep pj
    obtain ⟨v,pv,other⟩ := thermal_mass_threshold w k' l' ca cc nc cf low' p₂ q₂ r₂ zc cover' rep' pj
    obtain ⟨t,uv⟩ := (an_group w).reversible.toProbeSum.total u v
    obtain ⟨z,x,D',_,_,_,_,_,_,kx,kd,_,td,ed,_⟩ :=
      thermal_far w k' l' ca cb pj (ro_rise w pu.1 pv uv)
    obtain ⟨A,l,hit,al,pl,lj⟩ := one x D' kd ed (ro_trans w ⟨v,pv,uv⟩ td)
    obtain ⟨B,m,hit',bm,pm,mj⟩ := other x D' kd ed (ro_trans w ⟨u,pu,an_swap w uv⟩ td)
    have pa := (left kx hit).1
    obtain ⟨y,ab,_⟩ := am_total w (am_star_axis w (ro_self w pa.1)) B
    obtain ⟨g,yg,pg,gh⟩ := thermal_mass_gap w pa r₂ al bm pl pm lj mj ab prod sum ij
    exact ⟨y,g,⟨z,x,A,B,kx,hit,hit',ab⟩,yg,pg,gh⟩
  exact ⟨strict,close,thermal_least_upper w (fun v hv => (strict v hv).2) close⟩

#print axioms thermal_mass_sup
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
