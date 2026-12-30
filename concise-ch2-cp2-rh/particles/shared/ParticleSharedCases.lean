import ParticleSharedCube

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

/-- A self-conjugate endpoint and its quarter turn have the same
    norm. The second has conjugate ratio minus one, which cannot
    have cube one. -/
theorem particle_shared_cases (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (R' : X → X → Prop) (Z x y z : X) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    let closes := fun (H' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
      ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
        ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
          Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') →
    (∃ H' I' J' i k, cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧ H' f k ∧
      ¬ SameRow Q i k) →
    (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ mirror H' H' ∧ closes H') ∧
    (∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ ¬ closes H') := by
  intro cycle read mirror closes equation image witness
  obtain ⟨H',I',J',_,_,orbit,hit,_⟩ := witness
  obtain ⟨i,_,_,_,_,_,_,_,n,h,⟨k,ik,prod⟩,tn,rh⟩ := (equation H' I' J' orbit).mp hit
  have rk := am_star_axis w (am_star_rev w ik)
  have nk : NormAt Q e o k n := ⟨i,am_star_rev w ik,aq_comm w prod rk⟩
  obtain ⟨a,b,c,ab,unit,ai,bk⟩ := particle_rephase_half w ⟨k,ik,prod⟩ nk
  have cc := ac_star_product w ab ik ai bk
  have mul := aq_quad w unit prod ai bk am_one_left
  have cn : NormAt Q e o c n := ⟨c,cc,mul⟩
  have rc := am_star_axis w cc
  have nn : ¬ SameRow Q n o := fun no => am_one_live w
    ((am_zero w rh).mpr (.inr ((am_zero w tn).mpr (.inr no))))
  obtain ⟨A',B',C',ca,ga,ec,_⟩ := (image c).mp ⟨n,h,cn,tn,rh⟩
  obtain ⟨p,q,_,_,_,_,_,eg,_,pq,opp,_,_,qp,_⟩ := an_quarter w neg
  obtain ⟨u,pc,_⟩ := am_total w (ad_axis w (am_reverse w qp)) c
  obtain ⟨v,qc,_⟩ := am_total w (ad_axis w qp) c
  have uv := ac_star_product w pq cc pc qc
  have un : NormAt Q e o u n := ⟨v,uv,aq_quad w (am_reverse w qp) mul pc qc am_one_left⟩
  have nu : ¬ SameRow Q u o := fun uo => nn ((norm_zero w un).mpr uo)
  have gu := particle_reassociate w (sign_mul w neg opp) pc qc
  obtain ⟨D',E',U',cd,gd,eu,_⟩ := (image u).mp ⟨n,h,un,tn,rh⟩
  obtain ⟨d,cn',_⟩ := am_total w rc n
  have cube : hs_cube Q e o c d := ⟨n,mul,cn'⟩
  refine ⟨⟨A',B',C',ca,ga,⟨c,c,ec,ec,cc⟩,c,c,d,ec,cc,cube,cube⟩,
    ⟨D',E',U',cd,gd,?_⟩⟩
  rintro ⟨l,s,z,el,ls,lz,sz⟩
  have lu := particle_section_single w kc two three cd.1.1 el eu
  have sv := am_star_congr w ls uv lu
  have gl := am_move w gu am_refl (am_rev lu) (am_rev sv)
  have nl : ¬ SameRow Q l o := fun lo => nu (am_trans (am_rev lu) lo)
  obtain ⟨m,gg,gm⟩ := (particle_shared_ratio w (am_star_axis w ls) nl gl).mp ⟨z,lz,sz⟩
  have me := am_congr w gg (sign_unit w neg) am_refl am_refl
  exact eg (am_congr w gm (am_one_right w (ad_axis w gg)) am_refl me)

#print axioms particle_shared_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
