import ParticleSharedFlip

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

/-- Every exact graph has an exact exchanged graph, determined by
    conjugating its endpoint. The size equation is preserved. -/
theorem particle_shared_mirror (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j)
    (fe : W' f e)
    (swap : ∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b)) (Z : X) (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let live := fun (H' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
      ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
      ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
        ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
          Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') →
    (∀ H', exactGraph H' → live H' ∧ (∃ U', exactGraph U' ∧ SectionMove W' H' U') ∧
      ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C')) := by
  intro cycle read exactGraph live mirror equation image H' valid
  obtain ⟨I',J',orbit,hit⟩ := valid
  obtain ⟨i,j,k,ei,fk,hj,jz,ik,n,h,⟨l,il,prod⟩,tn,rh⟩ := (equation H' I' J' orbit).mp hit
  have lk := am_star_congr w il ik am_refl
  have ki := am_star_rev w ik
  have rk := am_star_axis w ki
  have ni : ¬ SameRow Q i o := by
    intro io
    have no := (am_zero w prod).mpr (.inl io)
    exact am_one_live w ((am_zero w rh).mpr (.inr ((am_zero w tn).mpr (.inr no))))
  have nz : ¬ SameRow Q Z o := fun zo => am_one_live w ((am_zero w jz).mpr (.inr zo))
  have fit := particle_shared_fit w kc two three mixed orbit.1 ei fk hj
  have test : ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C') := by
    rintro C' ⟨A',B',other,good⟩
    constructor
    · intro move
      exact ⟨i,k,ei,(move fe k).mp fk,ik⟩
    rintro ⟨u,v,eu,ev,uv⟩
    obtain ⟨a,b,c,ea,fc,cb,bz,ac,_⟩ := (equation C' A' B' other).mp good
    have ui := particle_section_single w kc two three orbit.1.1 eu ei
    have vk := am_star_congr w uv ik ui
    have ak := am_trans (particle_section_single w kc two three other.1.1 ea ev) vk
    have ci := am_star_congr w ac ki ak
    have bj := particle_action_cancel w nz bz jz
    have raw := particle_shared_fit w kc two three mixed other.1 ea fc cb
    have flip : PlaneFit Q e o C' (BlockTwo Q e o f) k j i o := by
      intro p A B C D block
      obtain ⟨q,pq,blend⟩ := raw p A B C D block
      exact ⟨q,pq,particle_blend_move w blend ⟨ak,bj,ci,am_refl⟩⟩
    intro p q pq
    exact particle_shared_flip w kc two three first second swap orbit.1 other.1 fit flip pq
  have kn : NormAt Q e o k n := ⟨i,ki,aq_comm w (am_move w prod am_refl lk am_refl) rk⟩
  obtain ⟨U',V',D',other,good,ek,_⟩ := (image k).mp ⟨n,h,kn,tn,rh⟩
  have liveU : exactGraph U' := ⟨V',D',other,good⟩
  exact ⟨⟨orbit.1,⟨i,ei,ni⟩,j,hj,jz⟩,⟨U',liveU,(test _ liveU).mpr ⟨i,k,ei,ek,ik⟩⟩,test⟩

#print axioms particle_shared_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
