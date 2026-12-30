import ParticleRotationReturn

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

/-- Transport a point action through the whole graph, keeping
    agreement invariant under all representative changes. -/
theorem particle_covariance_change (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T') (kr : TableAction K R') :
    let change := fun (T' R' U' : X → X → Prop) =>
      ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v)
    ∃ U', TableAction K U' ∧ TableAction L U' ∧ change T' R' U' ∧
      ∀ V', change T' R' V' → Equivalent V' U' := by
  intro change
  let U' := Chain (Chain T' R') (Reverse T')
  have ku := action_chain (action_chain kt kr) (hs_action_reverse kt)
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have atPoint : change T' R' U' := by
    intro x y u v xu yv
    constructor
    · rintro ⟨b,⟨a,xa,ab⟩,yb⟩
      obtain ⟨_,same,_⟩ := hs_action_linear w kc lp kt
      exact kr.respects ((hs_point_rows w kc lp a u).2.mp (same xa xu))
        ((hs_point_rows w kc lp b v).2.mp (same yb yv)) ab
    exact fun uv => ⟨v,⟨u,xu,uv⟩,yv⟩
  refine ⟨U',ku,(hs_same_group sol _).2.mp ku,atPoint,?_⟩
  intro V' move x y
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  exact (move x y u v xu yv).trans (atPoint x y u v xu yv).symm

/-- The complementary equation survives an arbitrary change of input. -/
theorem particle_covariance_sum (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (sum : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) :
    ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x := by
  intro x y z xy xz
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  obtain ⟨p,zp⟩ := kt.total z
  have s := sum u v p ((pass _ _ _ _ xu yv).mp xy) ((back _ _ _ _ xu zp).mp xz)
  exact (hs_action_linear w kc lp (hs_action_reverse kt)).2.2.1 yv zp xu s

/-- Reindexing both readings and the intervening motion preserves
    the entire section equation in both directions. -/
theorem particle_covariance_move (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') :
    SectionMove U' B' A' ↔ SectionMove R' I' H' := by
  constructor
  · intro mv u v uv z
    obtain ⟨x,xu⟩ := kt.onto u
    obtain ⟨y,yv⟩ := kt.onto v
    have xy := (pass _ _ _ _ xu yv).mpr uv
    exact (bi xu z).symm.trans ((mv xy z).trans (ah yv z))
  intro mv x y xy z
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  have uv := (pass _ _ _ _ xu yv).mp xy
  exact (bi xu z).trans ((mv uv z).trans (ah yv z).symm)

/-- The gain of an individual reading travels with the motion. -/
theorem particle_covariance_gain (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (ah : SectionMove T' A' H') (gain : MotionGain Q e o R' H' a) :
    MotionGain Q e o U' A' a := by
  intro x y i j xy xi yj
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  exact gain _ _ _ _ ((pass _ _ _ _ xu yv).mp xy) ((ah xu i).mp xi) ((ah yv j).mp yj)

#print axioms particle_covariance_change
#print axioms particle_covariance_sum
#print axioms particle_covariance_move
#print axioms particle_covariance_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
