import ParticleCouplingCompare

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

/-- On the full graph, moving just the second input is always
    possible. Every first weight persists under this operation. -/
theorem particle_coupling_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x))) :
    ∀ R', TableAction K R' → TableAction L R' → ∀ Φ, Coupling Q e o t K Φ →
      ∃ Ψ, Coupling Q e o t K Ψ ∧ (∀ x y v z, R' y v → (Ψ x y z ↔ Φ x v z)) ∧
        ∀ i, (∀ v, AxisWeight Q e o K L i (fun x z => Φ x v z)) →
          ∀ y, AxisWeight Q e o K L i (fun x z => Ψ x y z) := by
  intro R' ck cl Φ test
  obtain ⟨left,right⟩ := (select Φ).mp test
  let Ψ := fun x y z => ∃ v, R' y v ∧ Φ x v z
  have row : ∀ x, PowerSpace Q e o K r (Ψ x) ∧
      ∀ y v z, R' y v → (Ψ x y z ↔ Φ x v z) := by
    intro x
    have space := particle_power_space w kc lp r
    obtain ⟨H',ph,move⟩ := particle_space_pull space ck cl (right x)
    have same : Equivalent H' (Ψ x) := by
      intro y z
      constructor
      · intro hz
        obtain ⟨v,yv⟩ := ck.total y
        exact ⟨v,yv,(move y v z yv).mp hz⟩
      rintro ⟨v,yv,vz⟩
      exact (move y v z yv).mpr vz
    exact ⟨space.2.2.1 _ _ ph same,fun y v z yv => (same y z).symm.trans (move y v z yv)⟩
  refine ⟨Ψ,(select Ψ).mpr ⟨?_,fun x => (row x).1⟩,fun x => (row x).2,?_⟩
  · intro y
    obtain ⟨v,yv⟩ := ck.total y
    exact (particle_power_space w kc lp e).2.2.1 _ _ (left v)
      (fun x z => ((row x).2 y v z yv).symm)
  intro i weight y T' tk tl fix s phase
  obtain ⟨v,yv⟩ := ck.total y
  obtain ⟨h,pow,gain⟩ := weight v T' tk tl fix s phase
  exact ⟨h,pow,fun x u a b xu xa ub => gain x u a b xu
    (((row x).2 y v a yv).mp xa) (((row u).2 y v b yv).mp ub)⟩

theorem particle_coupling_exchange (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ph : PowerSpace Q e o K r H') (pj : PowerSpace Q e o K r J')
    (ff : SectionProduct Q e o F' F' H') (gg : SectionProduct Q e o G' G' J')
    (swap : ∀ x y, R' x y → ∀ a, F' x a ↔ G' y a) :
    ∀ x y z, R' x y → (H' x z ↔ J' y z) := by
  intro x y z xy
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 y).1
  have same := particle_section_single w kc two three pg.1 ((swap x y xy a).mp fa) gb
  obtain ⟨u,hu⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨v,jv⟩ := (particle_span w kc two three pj.1 y).1
  exact ⟨fun hz => particle_section_rows w kc pj.1 jv (am_rev
    (am_congr w (ff x a a z fa fa hz) (gg y b b v gb gb jv) same same)),
    fun jz => particle_section_rows w kc ph.1 hu
      (am_congr w (ff x a a u fa fa hu) (gg y b b z gb gb jz) same same)⟩

/-- The actual frame exchange interchanges both squares and keeps
    the middle term. Moving the second argument alone by that exchange
    loses diagonal agreement. -/
theorem particle_coupling_swap (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C')
    (rigid : ∀ R', (TableAction K R' ∧ PreservesDiagonal Q e o t K R' ↔
      ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s)) ∧
      (TableAction K R' → PreservesDiagonal Q e o t K R' →
        ∃ q, ∀ H', PowerSpace Q e o K r H' → MotionGain Q e o R' H' q)) :
    ∃ R', TableAction K R' ∧ TableAction L R' ∧ R' e f ∧ R' f e ∧
      ¬ PreservesDiagonal Q e o t K R' ∧
      (∀ x y z, R' x y → (A' x z ↔ C' y z)) ∧
      (∀ x y z, R' x y → (B' x z ↔ B' y z)) ∧
      (∀ x y z, R' x y → (C' x z ↔ A' y z)) := by
  have frame := particle_primitive_basis w
  obtain ⟨_,_,_,_,_,_,_,R',ck,cl,ef,fe,move⟩ := particle_primitive_swap w kc lp frame first second
  refine ⟨R',ck,cl,ef,fe,?_,particle_coupling_exchange w kc two three pf pg pa pc ff gg
    (fun x y xy a => (move x y xy a).1),?_,particle_coupling_exchange w kc two three pg pf pc pa gg ff
    (fun x y xy a => (move x y xy a).2)⟩
  · intro respect
    obtain ⟨s,_,eq⟩ := (rigid R').1.mp ⟨ck,respect⟩
    have se := (eq e f).mp ef
    have blank := ap_linear w frame.2.2.2 se (am_zero_right w (ad_axis w se))
    exact am_one_live w (ap_unique w frame.2.2.1 blank)
  intro x y z xy
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
  have ga := (move x y xy a).1.mp fa
  have fb := (move x y xy b).2.mp gb
  obtain ⟨u,bu⟩ := (particle_span w kc two three pb.1 x).1
  obtain ⟨v,bv⟩ := (particle_span w kc two three pb.1 y).1
  have ab : ∀ i j, B' x i → B' y j → SameRow Q i j := fun i j bi bj =>
    am_congr w (fg x a b i fa gb bi)
      (aq_comm w (fg y b a j fb ga bj) (particle_section_aligned w kc pf.1 fa)) am_refl am_refl
  exact ⟨fun bz => particle_section_rows w kc pb.1 bv (am_rev (ab z v bz bv)),
    fun bz => particle_section_rows w kc pb.1 bu (ab u z bu bz)⟩

#print axioms particle_coupling_pull
#print axioms particle_coupling_exchange
#print axioms particle_coupling_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
