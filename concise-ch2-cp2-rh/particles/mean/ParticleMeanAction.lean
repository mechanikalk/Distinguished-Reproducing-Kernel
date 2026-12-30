import ParticleMeanScale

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

/-- A multiplier realizing an action must be live. -/
theorem particle_mean_nonzero (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (rs : Aligned Q e s)
    (act : TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    ¬ SameRow Q s o := by
  intro so
  obtain ⟨u,eu,_⟩ := particle_area_total w kc two three ph e
  obtain ⟨v,su,_⟩ := am_total w rs u
  have vo := (am_zero w su).mpr (.inl so)
  have ev := particle_closure_scale w eu su
  have vv := (hs_action_linear w kc lp act).1 ev ev (particle_primitive_basis w).2.1
  exact am_one_live w (ap_unique w (ap_compat w vv vo am_refl am_refl) (ap_zero w v))

/-- Transfer a compact action and recover both kernel faces. -/
theorem particle_mean_action (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (eq : Equivalent H' I')
    (act : TableAction K (AreaOutput Q e o f I')) :
    TableAction K (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f H') := by
  have same := particle_mean_area (Q:=Q) (e:=e) (o:=o) (f:=f) eq
  exact particle_turns_action w kc lp two three ph
    (fun x y u v _ xu yv => (hs_action_linear w kc lp act).1 ((same x u).mp xu) ((same y v).mp yv))

/-- Composition of three maps depends only on the section graphs. -/
theorem particle_mean_order {e o f : X} {Q : X → X → Prop}
    (ha : Equivalent H' A') (ib : Equivalent I' B') (jc : Equivalent J' C') :
    (∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
       AreaOutput Q e o f J' x p) ↔
    (∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
       AreaOutput Q e o f C' x p) := by
  have h := particle_mean_area (Q:=Q) (e:=e) (o:=o) (f:=f) ha
  have i := particle_mean_area (Q:=Q) (e:=e) (o:=o) (f:=f) ib
  have j := particle_mean_area (Q:=Q) (e:=e) (o:=o) (f:=f) jc
  exact ⟨fun rule x u p xu up =>
    (j x p).mp (rule x u p ((i x u).mpr xu) ((h u p).mpr up)),
    fun rule x u p xu up => (j x p).mpr (rule x u p ((i x u).mp xu) ((h u p).mp up))⟩

#print axioms particle_mean_nonzero
#print axioms particle_mean_action
#print axioms particle_mean_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
