import HMAxis
import HMSimple

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

/-- The midpoint starts on the scalar axis. Its successive outputs
    stay there, so no transverse input reads them. The same must be
    true for every test determined by the orbit. -/
theorem hm_core_axis (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (needle : HMNeedle Q e o I F ι) (keep : HMKeep Q e o I A)
    (seed : HMProbe Q e o I F (A o o) ν N) (core : HMCore Q e o F (A o o) N U) :
    HMAxis Q e o I U.1 := by
  obtain ⟨idx,_,head,fill,spike,_⟩ := id ready
  refine hm_axis w ready needle core.1.1 ?_
  intro φ blank across t read
  let Y := ((e,φ),(o,φ))
  have sy : HOSpace Q e o F (A o o) Y := by
    refine ⟨(hk_input (Z:=Y.1) w idx head spike fill).mpr
      (am_move w am_one_left am_refl am_refl blank),am_null w,?_⟩
    exact fun _ _ _ _ val => ht_read_zero w val (.inr am_refl)
  have off : ∀ Z, HMOrbit Q e o F (A o o) N Z → HMRead Q e o F o Y Y Z := by
    intro Z orbit
    have axes := orbit (fun T => HMAxis Q e o I T.1 ∧ HMAxis Q e o I T.2)
      seed.2.2.2 (fun _ _ both act => hm_both_axes w ready needle keep act both)
    rintro _ _ _ ⟨a,b,low,high,add⟩
    obtain ⟨m,rev⟩ := ht_read_total (A:=Z.1) (B:=(e,φ)) w idx (hm_seen seed.1 orbit).1.1 am_unit
    have ao := (aq_star_zero w (ht_read_star w idx rev low)).mpr (hm_transverse w idx axes.1 across rev)
    have bo := ht_read_zero w high (.inl am_refl)
    exact am_move w am_zero_left am_refl am_refl (am_trans (am_rev ao) ((rc_add_zero w bo).mp add))
  obtain ⟨s,pair⟩ := ht_pair_total w idx (ho_valid sy) (ho_valid core.1)
  have so := (am_zero w (core.2 o Y Y sy sy off s s pair pair)).mpr (.inl am_refl)
  obtain ⟨a,b,test,high,add⟩ := pair
  have ao := am_trans ((rc_add_zero w (ht_read_zero w high (.inl am_refl))).mp add) so
  exact (aq_star_zero w (ht_read_star w idx test read)).mpr ao

/-- The old visibility requirement follows from the restriction.
    Neither condition occurs in the eigenpair test. -/
theorem hm_visible (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (needle : HMNeedle Q e o I F ι) (keep : HMKeep Q e o I A)
    (seed : HMProbe Q e o I F (A o o) ν N)
    (ev : HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V) :
    HKVisible Q e o I ν U ∧ HKEigen Q e o F (A o o) h U V := by
  refine ⟨⟨hm_core_axis w ready needle keep seed ev.1.1,?_⟩,hm_full w ready.1 ev⟩
  intro blank
  have valid := ho_valid ev.1.1.1
  obtain ⟨t,un⟩ := ht_pair_total w ready.1 valid (ho_valid seed.1)
  exact hm_detect w ready.1 ev un (ap_unique w (seed.2.1 _ _ _ valid blank un) (ap_zero w e))

theorem hm_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (word : HKWord Q e o K L i q W)
    (fam : HKFamily Q e o K L W I F ι ν A)
    (needle : HMNeedle Q e o I F ι) (keep : HMKeep Q e o I A)
    (seed : HMProbe Q e o I F (A o o) ν N)
    (ev : HMEigen Q e o F (A o o) (HMCore Q e o F (A o o) N) h U V)
    (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z)
    (col : Columns Q e o (Gaussian Q e o i) K L z q a b c g)
    (rep : RepresentsForm Q e o q a b c g (W d)) :
    Diagonal Q a c g o := by
  have pair := hm_visible w fam.1 needle keep seed ev
  have rh := am_star_axis w (hk_full w fam.1.1 pair.2).2.2
  exact (hk_diagonal w k' l' hi word fam rh ih dd col rep).mp ⟨U,V,pair⟩

#print axioms hm_core_axis
#print axioms hm_visible
#print axioms hm_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
