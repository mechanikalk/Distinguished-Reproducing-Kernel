import ParticleCovarianceChange
import ParticleCovarianceSign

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

/-- Graph equivalence is reflected by a surjective change of input. -/
theorem particle_covariance_equal (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v)) :
    Equivalent U' V' ↔ Equivalent R' S' := by
  constructor
  · intro eq u v
    obtain ⟨x,xu⟩ := kt.onto u
    obtain ⟨y,yv⟩ := kt.onto v
    exact (pass _ _ _ _ xu yv).symm.trans ((eq x y).trans (back _ _ _ _ xu yv))
  intro eq x y
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  exact (pass _ _ _ _ xu yv).trans ((eq u v).trans (back _ _ _ _ xu yv).symm)

/-- A triple sees both signs. Requiring the complementary action
    selects exactly one, even after an arbitrary change of input. -/
theorem particle_covariance_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (neg : IntrinsicSum Q e g o) (kt : TableAction K T') (kr : TableAction K R') (ku : TableAction K U')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J')
    (lift : ∀ T' V', TableAction K T' → TableAction K V' →
      ((∀ x y z, T' x y → V' x z → ∀ t,
        (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
        Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g))))
    (mate : ∃ V', TableAction K V' ∧ ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) :
    let follows := fun (R' H' I' J' : X → X → Prop) =>
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let hasMate := fun (U' : X → X → Prop) =>
      ∃ V', TableAction K V' ∧ ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x
    follows U' A' B' C' ∧
    (∀ D', TableAction K D' →
      (follows D' A' B' C' ↔ Equivalent D' U' ∨ Equivalent D' (Chain U' (am_mul Q e o g)))) ∧
    (∀ D', TableAction K D' → hasMate D' → follows D' A' B' C' → Equivalent D' U') ∧
    TableAction K (Chain U' (am_mul Q e o g)) ∧ TableAction L (Chain U' (am_mul Q e o g)) ∧
    ¬ Equivalent U' (Chain U' (am_mul Q e o g)) ∧
    follows (Chain U' (am_mul Q e o g)) A' B' C' ∧
    ¬ hasMate (Chain U' (am_mul Q e o g)) := by
  intro follows hasMate
  have minus : ∀ x y u v, T' x u → T' y v →
      (Chain U' (am_mul Q e o g) x y ↔ Chain R' (am_mul Q e o g) u v) := by
    intro x y u v xu yv
    constructor
    · rintro ⟨p,xp,py⟩
      obtain ⟨q,pq⟩ := kt.total p
      exact ⟨q,(pass _ _ _ _ xu pq).mp xp,(hs_action_linear w kc lp kt).2.2.2 pq yv py⟩
    rintro ⟨q,uq,qv⟩
    obtain ⟨p,pq⟩ := kt.onto q
    exact ⟨p,(pass _ _ _ _ xu pq).mpr uq,
      (hs_action_linear w kc lp (hs_action_reverse kt)).2.2.2 pq yv qv⟩
  have choices : ∀ D', TableAction K D' →
      (follows D' A' B' C' ↔ Equivalent D' U' ∨ Equivalent D' (Chain U' (am_mul Q e o g))) := by
    intro D' kd
    obtain ⟨Z',kz,_,orig,_⟩ := particle_covariance_change w kc lp (hs_action_reverse kt) kd
    have re : ∀ x y u v, T' x u → T' y v → (D' x y ↔ Z' u v) :=
      fun x y u v xu yv => (orig u v x y xu yv).symm
    have a := particle_covariance_move kt re ah bi
    have b := particle_covariance_move kt re bi cj
    have c := particle_covariance_move kt re cj ah
    have same := lift _ _ kr kz
    have eq := particle_covariance_equal kt re pass
    have opp := particle_covariance_equal kt re minus
    constructor
    · rintro ⟨da,db,dc⟩
      have step := same.mp (fun _ _ _ xy xz t =>
        ⟨(ih xy t).symm.trans (a.mp da xz t),(ji xy t).symm.trans (b.mp db xz t),
         (hj xy t).symm.trans (c.mp dc xz t)⟩)
      rcases step with pos|no
      · exact .inl (eq.mpr (fun x y => (pos x y).symm))
      exact .inr (opp.mpr no)
    intro option
    have signs : Equivalent R' Z' ∨ Equivalent Z' (Chain R' (am_mul Q e o g)) := by
      rcases option with pos|no
      · exact .inl (fun x y => (eq.mp pos x y).symm)
      exact .inr (opp.mp no)
    have agree := same.mpr signs
    refine ⟨a.mpr ?_,b.mpr ?_,c.mpr ?_⟩
    · intro x z xz t
      obtain ⟨y,xy⟩ := kr.total x
      exact (ih xy t).trans (agree x y z xy xz t).1
    · intro x z xz t
      obtain ⟨y,xy⟩ := kr.total x
      exact (ji xy t).trans (agree x y z xy xz t).2.1
    intro x z xz t
    obtain ⟨y,xy⟩ := kr.total x
    exact (hj xy t).trans (agree x y z xy xz t).2.2
  obtain ⟨ko,lo,apart⟩ := particle_rotation_opposite w kc lp neg ku
  refine ⟨(choices _ ku).mpr (.inl (fun _ _ => Iff.rfl)),choices,?_,ko,lo,apart,
    (choices _ ko).mpr (.inr (fun _ _ => Iff.rfl)),?_⟩
  · intro D' kd comp followsD
    rcases (choices _ kd).mp followsD with yes|no
    · exact yes
    exact False.elim (particle_covariance_sign w kc lp neg ku kd no mate comp)
  exact particle_covariance_sign w kc lp neg ku ko (fun _ _ => Iff.rfl) mate

#print axioms particle_covariance_equal
#print axioms particle_covariance_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
