import HNWave
import HNOrder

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

variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {U₀ V₀ Y₀ Z₀ P₀ R₀ T₀ S₀ U₁ V₁ Y₁ Z₁ P₁ R₁ T₁ S₁ U₂ V₂ Y₂ Z₂ : γ → X → Prop}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}
variable {𝒞 : (γ → X → Prop) → Prop}

/-- Read the same order on an advancing observation and on the two
    columns. At a geometric observation the final pair is fixed. -/
theorem hn_columns (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (step : ∀ j, Λ j → Λ (δ j))
    (order : HNOrder Q e o K L i q W Λ δ L₀) (dd : am_mul Q e o d d z) :
    ∃ u h v g, Columns Q e o (Gaussian Q e o i) K L z q u h v g ∧
      RepresentsForm Q e o q u h v g (W d) ∧
      ∀ B U H Y J, L₀ U H Y J → HNZero Q o Λ U → HNEq Q Λ H B →
        HNWave Q e o Λ δ z B → HNColumn Q e o Λ B Y J q v g := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  have rz := am_closed w dd (ad_axis w dd)
  suffices WeakString Q e o K L i d q (W d) ∧
    ∃ u h v g, Columns Q e o (Gaussian Q e o i) K L z q u h v g ∧
      RepresentsForm Q e o q u h v g (W d) ∧
      ∀ B U H Y J, L₀ U H Y J → HNZero Q o Λ U → HNEq Q Λ H B →
        HNWave Q e o Λ δ z B → HNColumn Q e o Λ B Y J q v g from this.2
  refine order (fun q T R => WeakString Q e o K L i d q (T d) ∧
    ∃ u h v g, Columns Q e o (Gaussian Q e o i) K L z q u h v g ∧
      RepresentsForm Q e o q u h v g (T d) ∧
      ∀ B U H Y J, R U H Y J → HNZero Q o Λ U → HNEq Q Λ H B →
        HNWave Q e o Λ δ z B → HNColumn Q e o Λ B Y J q v g) ?_ ?_
  · intro p b cov pe
    have he := (unit_one w hi).1
    have hp := (weak_quotient w hi he (am_one_live w) cov pe).1
    obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
    have edge := residual_prime_edge w hi eq k' l' hp he (am_one_live w) pe pn
    have rn := (norm_pair_axis w pn).1
    have init : Columns Q e o (Gaussian Q e o i) K L z e e e o e := fun _ start _ => start
    obtain ⟨u,h,one⟩ := norm_step_total w rz rn e e
    obtain ⟨v,g,two⟩ := norm_step_total w rz rn o e
    refine ⟨weak_start cov pe,u,h,v,g,columns_step init edge one two,
      represents_start w k' l' dd pn pe one two,?_⟩
    intro B U H Y J move zero same wave
    refine hn_wave_step w step am_unit (am_null w) am_unit pe pn two wave
      ⟨move.1,move.2.1,?_⟩ move
    intro l hl c x y bc ux hy
    exact ⟨⟨o,am_move (x:=x) w am_one_left am_refl am_refl (zero l hl x ux),am_zero_left⟩,
      c,am_move (x:=y) w am_one_left am_refl am_refl (same l hl y c hy bc),am_one_left⟩
  rintro q T R p b ⟨path,u,h,v,g,col,rep,pass⟩ cov pq
  obtain ⟨hq,nq⟩ := string_mark w hi path
  have hp := (weak_quotient w hi hq nq cov pq).1
  obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
  have rn := (norm_pair_axis w pn).1
  have edge := residual_prime_edge w hi eq k' l' hp hq nq pq pn
  obtain ⟨x,j,one⟩ := norm_step_total w rz rn u h
  obtain ⟨y,k,two⟩ := norm_step_total w rz rn v g
  refine ⟨weak_append path cov pq,x,j,y,k,columns_step col edge one two,
    represents_append w hi k' l' dd path rep pn pq one two,?_⟩
  rintro B U H Y J ⟨V,G,old,move⟩ zero same wave
  obtain ⟨_,_,rv,rg,_⟩ := weak_columns_area w hi k' l' col
  exact hn_wave_step w step (gaussian_axis w hq) rv rg pq pn two wave
    (pass B U H V G old zero same wave) move

/-- The geometric discrepancy of agreeing observers cannot survive
    on a copy whose second column reaches a live midpoint. -/
theorem hn_exclude (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (step : ∀ j, Λ j → Λ (δ j))
    (order : HNOrder Q e o K L i q W Λ δ L₀) (dd : am_mul Q e o d d z)
    (mode : JoinedMode Q e o (W d)) (wave : HNWave Q e o Λ δ z P₀)
    (endpoints : HNEnd Q o Λ L₀ P₀) : HNZero Q o Λ P₀ := by
  obtain ⟨u,h,v,g,col,rep,pass⟩ := hn_columns w k' l' hi step order dd
  have path := hk_at (hn_order_word order) d
  have diag := (joined_mode_iff w hi k' l' dd path col rep).mp mode
  have nv := weak_midpoint_live w hi k' l' (am_closed w dd (ad_axis w dd)) col diag
  obtain ⟨U,H,Y,J,run,start,finish,same⟩ := endpoints
  obtain ⟨has,flux,read⟩ := pass P₀ U H Y J run start same wave
  intro l hl c pc
  obtain ⟨y,yy⟩ := has l hl
  obtain ⟨j,jj⟩ := flux l hl
  obtain ⟨a,qy,vc⟩ := (read l hl c y j pc yy jj).1
  rcases (am_zero w vc).mp ((am_zero w qy).mpr (.inr (finish l hl y yy))) with vo|co
  · exact (nv vo).elim
  exact co

#print axioms hn_columns
#print axioms hn_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
