import ParticleSharedGain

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

/-- Every root realizes both kinds of motion on both kernel faces. -/
theorem particle_shared_actions (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kw : TableAction K W') (lw : TableAction L W') :
    (∀ s, hs_cube Q e o s e →
      TableAction K (am_mul Q e o s) ∧ TableAction L (am_mul Q e o s) ∧
      TableAction K (Chain W' (am_mul Q e o s)) ∧ TableAction L (Chain W' (am_mul Q e o s)) ∧
      Equivalent (Chain (Reverse W') (Chain W' (am_mul Q e o s))) (am_mul Q e o s)) := by
  intro s cube
  have self : Equivalent (am_mul Q e o s) (am_mul Q e o s) := fun _ _ => Iff.rfl
  obtain ⟨ck,cl,_⟩ := particle_center_suffices w kc lp two three cube self
  refine ⟨ck.1,cl.1,action_chain kw ck.1,action_chain lw cl.1,?_⟩
  intro x y
  constructor
  · rintro ⟨u,ux,v,uv,vy⟩
    exact am_move w vy am_refl ((hs_action_linear w kc lp kw).2.1 uv ux) am_refl
  intro xy
  obtain ⟨u,ux⟩ := kw.onto x
  exact ⟨u,ux,x,ux,xy⟩

/-- The labels cannot collapse to one label, even when the source and
    target quadratics are unrelated. Compare at the unit and take
    a preimage of a nonzero target reading. -/
theorem particle_shared_clash (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kt : TableAction K T') (pu : PowerSpace Q e o K e U')
    (pi : PowerSpace Q e o K r I') (pd : PowerSpace Q e o K r D')
    (ei : H' e i) (ni : ¬ SameRow Q i o) (ej : D' e j) (nj : ¬ SameRow Q j o) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    ¬ (carries T' F' H' U' C' ∧ carries T' G' I' U' D') := by
  intro carries both
  obtain ⟨p,ep⟩ := kt.total e
  have basis := particle_primitive_basis w
  obtain ⟨a,b,ua,_,ab⟩ := (both.1 e p e p ep ep i).mp
    ⟨e,i,(first e e).mpr basis.2.1,ei,am_one_left⟩
  obtain ⟨y,ye⟩ := kt.onto e
  obtain ⟨l,yl⟩ := (particle_span w kc two three pi.1 y).1
  obtain ⟨c,d,uc,ed,cd⟩ := (both.2 e p y e ep ye o).mp
    ⟨o,l,(second e o).mpr basis.2.2.2,yl,am_zero_left⟩
  have ca := particle_section_single w kc two three pu.1 uc ua
  have dj := particle_section_single w kc two three pd.1 ed ej
  rcases (am_zero w (am_move w cd ca dj am_refl)).mp am_refl with ao|jo
  · exact ni ((am_zero w ab).mpr (.inl ao))
  exact nj jo

#print axioms particle_shared_actions
#print axioms particle_shared_clash
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
