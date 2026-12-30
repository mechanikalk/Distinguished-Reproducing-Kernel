import ParticleCouplingSix
import ParticleCouplingShift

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

/-- Restrict a separated evaluation to equal inputs. The two
    products are read on the original span. -/
theorem particle_coupling_value (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J')
    (ea : Equivalent (Φ e) H') (fb : Equivalent (Φ f) J')
    (pu : PowerSpace Q e o K t U') (pv : PowerSpace Q e o K t V')
    (fh : SectionProduct Q e o F' H' U') (gj : SectionProduct Q e o G' J' V') :
    Equivalent (SectionAdd Q U' V') (fun x z => Φ x x z) := by
  obtain ⟨other,eh,fj⟩ := particle_coupling_realize w kc lp two three select first second ph pj
  have expand := particle_coupling_unique w kc two three select test other
    (fun x z => (ea x z).trans (eh x z).symm) (fun x z => (fb x z).trans (fj x z).symm)
  have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  intro x z
  refine Iff.trans ?_ (expand x x z).symm
  constructor
  · rintro ⟨u,v,hu,hv,uv⟩
    obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
    obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
    obtain ⟨c,hc⟩ := (particle_span w kc two three ph.1 x).1
    obtain ⟨d,jd⟩ := (particle_span w kc two three pj.1 x).1
    exact ⟨a,b,fa,gb,u,v,⟨c,hc,fh x a c u fa hc hu⟩,⟨d,jd,gj x b d v gb jd hv⟩,uv⟩
  rintro ⟨a,b,fa,gb,l,m,⟨c,hc,ac⟩,⟨d,jd,bd⟩,lm⟩
  obtain ⟨u,hu⟩ := (particle_span w kc two three pu.1 x).1
  obtain ⟨v,hv⟩ := (particle_span w kc two three pv.1 x).1
  exact ⟨l,m,particle_section_rows w kc pu.1 hu (am_congr w (fh x a c u fa hc hu) ac am_refl am_refl),
    particle_section_rows w kc pv.1 hv (am_congr w (gj x b d v gb jd hv) bd am_refl am_refl),lm⟩

/-- No terms besides the two middle coefficients merge on the diagonal. -/
theorem particle_coupling_coeff (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J')
    (ea : Equivalent (Φ e) H') (fb : Equivalent (Φ f) J')
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) a i j o)
    (aux : PlaneFit Q e o J' (BlockTwo Q e o f) u v d o)
    (ra : Aligned Q e a) (ri : Aligned Q e i) (rj : Aligned Q e j)
    (ru : Aligned Q e u) (rv : Aligned Q e v) (rd : Aligned Q e d)
    (iu : IntrinsicSum Q i u b) (jv : IntrinsicSum Q j v c) :
    PowerSpace Q e o K t (fun x z => Φ x x z) ∧
      SectionChart Q e o f (fun x z => Φ x x z) a b c d := by
  obtain ⟨U',_,pu,_,fh,_,fitU,_⟩ := particle_coupling_shift w kc two three first second ph fit ra ri rj
  obtain ⟨_,V',_,pv,_,gj,_,fitV⟩ := particle_coupling_shift w kc two three first second pj aux ru rv rd
  have eq := particle_coupling_value w kc lp two three select first second test ph pj ea fb pu pv fh gj
  have space := particle_power_space w kc lp t
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have chart := particle_chart_add w ((particle_block_chart w).2.2 fitU)
    ((particle_block_chart w).2.2 fitV) (zero a).2 iu jv (zero d).1
  exact ⟨space.2.2.1 _ _ (space.2.1.2 _ _ pu pv) eq,particle_chart_equiv chart eq⟩

theorem particle_coupling_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (test : Coupling Q e o t K Φ) :
    PowerSpace Q e o K t (fun x z => Φ x x z) ∧
      ∃ a i j u v d b c, SectionChart Q e o f (Φ e) a i j o ∧
        SectionChart Q e o f (Φ f) u v d o ∧ IntrinsicSum Q i u b ∧ IntrinsicSum Q j v c ∧
        SectionChart Q e o f (fun x z => Φ x x z) a b c d := by
  have right := ((select Φ).mp test).2
  obtain ⟨a,i,j,ra,ri,rj,fit⟩ :=
    (particle_block_complete w kc two three (right e).1).2.2.1 (right e).2
  obtain ⟨u,v,d,ru,rv,rd,aux⟩ :=
    (particle_block_complete w kc two three (right f).1).2.2.1 (right f).2
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,iu⟩ := add i u
  obtain ⟨c,jv⟩ := add j v
  obtain ⟨pd,chart⟩ := particle_coupling_coeff w kc lp two three select first second test
    (right e) (right f) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    fit aux ra ri rj ru rv rd iu jv
  exact ⟨pd,a,i,j,u,v,d,b,c,(particle_block_chart w (d:=o)).2.1 fit,
    (particle_block_chart w (d:=o)).2.1 aux,iu,jv,chart⟩

#print axioms particle_coupling_value
#print axioms particle_coupling_coeff
#print axioms particle_coupling_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
