import ParticleCouplingTest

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

/-- A candidate realizing independently prescribed readings on the
    two frame vectors. This expression is absent from the test. -/
def CrossEvaluation (Q : X → X → Prop) (e o : X) (F' G' H' J' : X → X → Prop)
    (x y z : X) : Prop :=
  ∃ a b, F' x a ∧ G' x b ∧
    SectionAdd Q (SectionScale Q e o a H') (SectionScale Q e o b J') y z

theorem particle_coupling_right (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (ph : PowerSpace Q e o K j H') (pj : PowerSpace Q e o K j J') (x : X) :
    PowerSpace Q e o K j (CrossEvaluation Q e o F' G' H' J' x) := by
  obtain ⟨a,fa⟩ := (particle_span w kc two three sf x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three sg x).1
  have space := particle_power_space w kc lp j
  have linear := space.2.1
  have ah := linear.1 a _ (particle_section_aligned w kc sf fa) ph
  have bj := linear.1 b _ (particle_section_aligned w kc sg gb) pj
  refine space.2.2.1 _ _ (linear.2 _ _ ah bj) ?_
  intro y z
  constructor
  · exact fun sum => ⟨a,b,fa,gb,sum⟩
  rintro ⟨u,v,fu,gv,l,m,⟨c,hc,uc⟩,⟨d,jd,vd⟩,lm⟩
  exact ⟨l,m,⟨c,hc,am_move w uc (particle_section_single w kc two three sf fu fa) am_refl am_refl⟩,
    ⟨d,jd,am_move w vd (particle_section_single w kc two three sg gv gb) am_refl am_refl⟩,lm⟩

theorem particle_coupling_transpose (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sj : SectionSpan Q e o (fun _ => True) K J') :
    CrossEvaluation Q e o F' G' H' J' x y z ↔ CrossEvaluation Q e o H' J' F' G' y x z := by
  constructor
  · rintro ⟨a,b,fa,gb,l,m,⟨c,hc,ac⟩,⟨d,jd,bd⟩,lm⟩
    exact ⟨c,d,hc,jd,l,m,⟨a,fa,aq_comm w ac (particle_section_aligned w kc sh hc)⟩,
      ⟨b,gb,aq_comm w bd (particle_section_aligned w kc sj jd)⟩,lm⟩
  rintro ⟨c,d,hc,jd,l,m,⟨a,fa,ca⟩,⟨b,gb,db⟩,lm⟩
  exact ⟨a,b,fa,gb,l,m,⟨c,hc,aq_comm w ca (particle_section_aligned w kc sf fa)⟩,
    ⟨d,jd,aq_comm w db (particle_section_aligned w kc sg gb)⟩,lm⟩

theorem particle_coupling_realize (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J') :
    let Φ := CrossEvaluation Q e o F' G' H' J'
    Coupling Q e o t K Φ ∧ Equivalent (Φ e) H' ∧ Equivalent (Φ f) J' := by
  intro Φ
  have pf := (particle_primitive_label w kc two three).mpr ⟨e,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  have right := particle_coupling_right w kc lp two three pf.1 pg.1 ph pj
  have left : ∀ y, PowerSpace Q e o K e (fun x z => Φ x y z) := by
    intro y
    refine (particle_power_space w kc lp e).2.2.1 _ _
      (particle_coupling_right w kc lp two three ph.1 pj.1 pf pg y) ?_
    exact fun _ _ => particle_coupling_transpose w kc ph.1 pj.1 pf.1 pg.1
  have base := particle_primitive_basis w
  have fe := (first e e).mpr base.2.1
  have go := (second e o).mpr base.2.2.2
  have fo := (first f o).mpr (ap_swap w base.2.2.2 am_star_zero)
  have ge := (second f e).mpr base.2.2.1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have eh : ∀ y z, H' y z → Φ e y z := by
    intro y z hz
    obtain ⟨b,jb⟩ := (particle_span w kc two three pj.1 y).1
    exact ⟨e,o,fe,go,z,o,⟨z,hz,am_one_left⟩,⟨b,jb,am_zero_left⟩,(zero z).2⟩
  have fj : ∀ y z, J' y z → Φ f y z := by
    intro y z jz
    obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 y).1
    exact ⟨o,e,fo,ge,o,z,⟨a,ha,am_zero_left⟩,⟨z,jz,am_one_left⟩,(zero z).1⟩
  refine ⟨(select Φ).mpr ⟨left,right⟩,?_,?_⟩
  · intro y z
    obtain ⟨a,ha⟩ := (particle_span w kc two three ph.1 y).1
    exact ⟨fun h => particle_section_rows w kc ph.1 ha
      (particle_section_single w kc two three (right e).1 (eh y a ha) h),eh y z⟩
  intro y z
  obtain ⟨b,jb⟩ := (particle_span w kc two three pj.1 y).1
  exact ⟨fun h => particle_section_rows w kc pj.1 jb
    (particle_section_single w kc two three (right f).1 (fj y b jb) h),fj y z⟩

#print axioms CrossEvaluation
#print axioms particle_coupling_right
#print axioms particle_coupling_transpose
#print axioms particle_coupling_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
