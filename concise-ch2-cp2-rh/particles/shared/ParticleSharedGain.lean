import ParticleMeanReturn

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

/-- The first input at unit reading fixes the gain on every other
    first input. The same gain multiplies the entire second graph. -/
theorem particle_shared_gain (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (pu : PowerSpace Q e o K e U')
    (ph : PowerSpace Q e o K r H') (pc : PowerSpace Q e o K r C')
    (tx : T' x u) (te : T' e v) (fx : F' x e) (us : U' u s)
    (ei : H' e i) (ni : ¬ SameRow Q i o) :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    carries T' F' H' U' C' →
      SectionMove T' H' (SectionScale Q e o s C') ∧
      ∀ x y a b, T' x y → F' x a → U' y b → am_mul Q e o s a b := by
  intro carries move
  have slice : SectionMove T' H' (SectionScale Q e o s C') := by
    intro p q pq j
    constructor
    · intro hp
      obtain ⟨a,b,ua,cb,ab⟩ := (move x u p q tx pq j).mp ⟨e,j,fx,hp,am_one_left⟩
      exact ⟨b,cb,am_move w ab (particle_section_single w kc two three pu.1 ua us) am_refl am_refl⟩
    rintro ⟨b,cb,sb⟩
    obtain ⟨a,d,fa,hd,ad⟩ := (move x u p q tx pq j).mpr ⟨s,b,us,cb,sb⟩
    have ae := particle_section_single w kc two three pf.1 fa fx
    exact particle_section_rows w kc ph.1 hd (am_congr w am_one_left ad (am_rev ae) am_refl)
  obtain ⟨c,vc,sc⟩ := (slice te i).mp ei
  have nc : ¬ SameRow Q c o := fun co => ni ((am_zero w sc).mpr (.inr co))
  refine ⟨slice,?_⟩
  intro p q a b pq fa ub
  have ra := particle_section_aligned w kc pf.1 fa
  obtain ⟨z,ai,_⟩ := am_total w ra i
  obtain ⟨l,m,ul,vm,lm⟩ := (move p q e v pq te z).mp ⟨a,i,fa,ei,ai⟩
  have bc := am_move w lm (particle_section_single w kc two three pu.1 ul ub)
    (particle_section_single w kc two three pc.1 vm vc) am_refl
  obtain ⟨_,sa,_⟩ := am_total w (ad_axis w sc) a
  have dc := am_compose w (aq_comm w sa ra) sc ai
  exact am_move w sa am_refl am_refl (particle_action_cancel w nc dc bc)

/-- An equality between two scaled graphs with the same live mean
    also equates their scales. -/
theorem particle_shared_balance (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (means : ∀ H', PowerSpace Q e o K r H' → ∃ j, Aligned Q e j ∧
      ∀ c, CyclicMean Q e o t x y z H' c ↔ SameRow Q c j)
    (times : ∀ H' j a b, CyclicMean Q e o t x y z H' j →
      am_mul Q e o a j b → CyclicMean Q e o t x y z (SectionScale Q e o a H') b)
    (pc : PowerSpace Q e o K r C') (ra : Aligned Q e a) (rb : Aligned Q e b)
    (cj : CyclicMean Q e o t x y z C' j) (dk : CyclicMean Q e o t x y z D' k)
    (jz : am_mul Q e o j Z e) (kz : am_mul Q e o k Z e)
    (sub : ∀ p q, SectionScale Q e o b D' p q → SectionScale Q e o a C' p q) :
    SameRow Q a b := by
  have nz : ¬ SameRow Q Z o := fun zo => am_one_live w ((am_zero w jz).mpr (.inr zo))
  have nj : ¬ SameRow Q j o := fun jo => am_one_live w ((am_zero w jz).mpr (.inl jo))
  have kj := particle_action_cancel w nz kz jz
  obtain ⟨u,aj,_⟩ := am_total w ra j
  obtain ⟨v,bk,_⟩ := am_total w rb k
  obtain ⟨i,l,m,p,q,xi,yl,zm,lm,ip,tv⟩ := times _ _ _ _ dk bk
  have cv : CyclicMean Q e o t x y z (SectionScale Q e o a C') v :=
    ⟨i,l,m,p,q,sub _ _ xi,sub _ _ yl,sub _ _ zm,lm,ip,tv⟩
  obtain ⟨_,_,row⟩ := means _ ((particle_power_space w kc lp r).2.1.1 a _ ra pc)
  have vu := am_trans ((row v).mp cv) (am_rev ((row u).mp (times _ _ _ _ cj aj)))
  exact particle_action_cancel w nj aj (am_move w bk am_refl kj vu)

#print axioms particle_shared_gain
#print axioms particle_shared_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
