import ParticleSharedScalar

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

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Allow the two targets to be different. Surjectivity exposes the
    two scaled targets on the whole plane before the mean is compared. -/
theorem particle_shared_direct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b)
    (low : ∀ H', PowerSpace Q e o K r H' → Coupling Q e o t K (OuterReading Q e o F' H'))
    (high : ∀ H', PowerSpace Q e o K r H' → Coupling Q e o t K (OuterReading Q e o G' H')) (Z : X) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
    let live := fun (H' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
      ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
    (∀ T' H' C' D', TableAction K T' → live H' → live C' → live D' →
      (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
        fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) := by
  intro carries fixed live T' H' C' D' kt h c d
  obtain ⟨ph,⟨i,ei,ni⟩,j,hj,jz⟩ := h
  obtain ⟨pc,_,l,cl,lz⟩ := c
  obtain ⟨pd,_,k,dk,kz⟩ := d
  constructor
  · rintro ⟨left,right⟩
    obtain ⟨u,tx⟩ := kt.total x
    obtain ⟨v,te⟩ := kt.total e
    obtain ⟨s,us⟩ := (particle_span w kc two three pf.1 u).1
    obtain ⟨b,ub⟩ := (particle_span w kc two three pg.1 u).1
    have rs := particle_section_aligned w kc pf.1 us
    have rb := particle_section_aligned w kc pg.1 ub
    obtain ⟨hc,ft⟩ := particle_shared_gain w kc two three pf pf ph pc tx te fx us ei ni left
    obtain ⟨hd,_⟩ := particle_shared_gain w kc two three pg pg ph pd tx te gx ub ei ni right
    have sb : SameRow Q s b := by
      refine particle_shared_balance w kc lp means times pc rs rb cl dk lz kz ?_
      intro p q dq
      obtain ⟨y,yp⟩ := kt.onto p
      exact (hc yp q).mp ((hd yp q).mpr dq)
    obtain ⟨hd',gt⟩ := particle_shared_gain w kc two three pg pg ph pd tx te gx
      (particle_section_rows w kc pg.1 ub (am_rev sb)) ei ni right
    have scalar := particle_shared_scalar w kc lp first second kt rs ft gt
    obtain ⟨cube,ec⟩ := particle_shared_cube w kc lp two three means times kt rs scalar ph pc hj cl jz lz hc
    exact ⟨⟨s,cube,scalar⟩,ec,
      (particle_shared_cube w kc lp two three means times kt rs scalar ph pd hj dk jz kz hd').2⟩
  rintro ⟨⟨s,cube,eq⟩,ec,ed⟩
  have central := particle_center_suffices w kc lp two three cube eq
  have keep : ∀ U' V', Coupling Q e o t K (OuterReading Q e o U' H') →
      Equivalent H' V' → carries T' U' H' U' V' := by
    intro U' V' joint same p u q v pu qv a
    refine (joint.2.2 T' kt central.2.2 p q u v pu qv a).trans ?_
    constructor
    · rintro ⟨l,m,ul,vm,prod⟩
      exact ⟨l,m,ul,(same v m).mp vm,prod⟩
    rintro ⟨l,m,ul,vm,prod⟩
    exact ⟨l,m,ul,(same v m).mpr vm,prod⟩
  exact ⟨keep _ _ (low _ ph) ec,keep _ _ (high _ ph) ed⟩

#print axioms particle_shared_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
