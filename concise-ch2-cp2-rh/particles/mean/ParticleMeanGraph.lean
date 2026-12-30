import ParticleMeanExact
import ParticleMeanEquation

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

/-- The other two graphs are determined once the first is
    known. Totality of the rotation suffices. -/
theorem particle_mean_next (kr : TableAction K R')
    (ih : SectionMove R' I' H') (ba : SectionMove R' B' A')
    (ha : Equivalent H' A') : Equivalent I' B' := by
  intro x s
  obtain ⟨y,xy⟩ := kr.total x
  exact (ih xy s).trans ((ha y s).trans (ba xy s).symm)

theorem particle_mean_graph (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (norm : NormAt Q e o Z t) (rz : Aligned Q e Z) (nz : ¬ SameRow Q Z o)
    (kr : TableAction K R')
    (mixed : ∀ H' i j k, PowerSpace Q e o K r H' → Aligned Q e i → Aligned Q e j →
      Aligned Q e k → PlaneFit Q e o H' (BlockTwo Q e o f) i j k o →
      ∀ a, CyclicMean Q e o t x y z H' a ↔ SameRow Q a j) :
    let scale := fun (d : X) (H' : X → X → Prop) => SectionScale Q e o d H'
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let passes := fun H' : X → X → Prop =>
      PowerSpace Q e o K r H' ∧ CyclicMean Q e o t x y z H' e ∧
      ((∃ I', PowerSpace Q e o K r I' ∧ SectionMove R' I' H' ∧
        ∃ D', PowerSpace Q e o K r D' ∧
        ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
          AreaOutput Q e o f D' x p) ∧
      (∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
        TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))))
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    (∀ H', PowerSpace Q e o K r H' → ∃ I' J', cycle H' I' J') →
    (∀ i, (∃ n, NormAt Q e o i n ∧ am_mul Q e o r n e) ↔
      ∃ H', passes H' ∧ H' e i ∧ ∀ I', passes I' → I' e i → Equivalent H' I') →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔ passes (scale Z H'))) →
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
      ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
        ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
          Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') := by
  intro scale cycle passes read cycles graphs exacts equation i
  constructor
  · intro size
    obtain ⟨n,h,⟨k,ik,prod⟩,tn,rh⟩ := size
    have ri := am_star_axis w ik
    have rk := am_star_axis w (am_star_rev w ik)
    obtain ⟨j,rj,_,_,_,jz,_⟩ := am_inverse w rz nz
    obtain ⟨H',span,power,fit⟩ := (particle_block_realize w kc two three).2.1 i j k ri rj rk
    have ph : PowerSpace Q e o K r H' := ⟨span,power⟩
    obtain ⟨ei,fk⟩ := particle_tripod_ends w kc ph fit
    have mj := (mixed H' i j k ph ri rj rk fit j).mpr am_refl
    obtain ⟨I',J',orbit⟩ := cycles H' ph
    have good := (equation H' I' J' orbit).mpr
      ⟨i,j,k,ei,fk,mj,jz,ik,n,h,⟨k,ik,prod⟩,tn,rh⟩
    refine ⟨H',I',J',orbit,good,ei,?_⟩
    intro A' B' C' other hit ai
    obtain ⟨c,zi,_⟩ := am_total w rz i
    have half := (particle_mean_sixth w norm ri zi).mp ⟨n,h,⟨k,ik,prod⟩,tn,rh⟩
    obtain ⟨_,_,_,only⟩ := (graphs c).mp half
    have eq := only _ ((exacts H' I' J' orbit).mp good) ⟨i,ei,zi⟩
    have eq' := only _ ((exacts A' B' C' other).mp hit) ⟨i,ai,zi⟩
    have ha := particle_mean_cancel w kc ph other.1 rz nz
      (fun x y => (eq x y).symm.trans (eq' x y))
    have ib := particle_mean_next kr orbit.2.2.2.1 other.2.2.2.1 ha
    exact ⟨ha,ib,particle_mean_next kr orbit.2.2.2.2.1 other.2.2.2.2.1 ib⟩
  rintro ⟨H',I',J',orbit,hit,ei,_⟩
  obtain ⟨_,_,_,ea,_,_,_,_,n,h,⟨v,av,nv⟩,tn,rh⟩ := (equation H' I' J' orbit).mp hit
  have ai := particle_section_single w kc two three orbit.1.1 ea ei
  exact ⟨n,h,⟨v,am_star_move w av ai am_refl,am_move w nv ai am_refl am_refl⟩,tn,rh⟩

#print axioms particle_mean_next
#print axioms particle_mean_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
