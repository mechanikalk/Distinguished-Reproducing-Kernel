import ParticleCovarianceReturn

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

/-- Resolve both terms of the diagonal with the two complementary
    motions. A mixed or completely blank table needs no scalar gain. -/
theorem particle_probe_parts (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (ph : SixthPair Q e o a b)
    (kr : TableAction K R') (ks : TableAction K S')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (coupled : Coupling Q e o t K Φ) (other : Coupling Q e o t K Ψ)
    (dr : ∀ x y, R' x y → ∀ z, Φ y x z ↔ Ψ y x z)
    (ds : ∀ x y, S' x y → ∀ z, Φ y x z ↔ Ψ y x z) (x : X) :
    ∃ i j, OuterReading Q e o F' (Φ e) x x i ∧ OuterReading Q e o G' (Φ f) x x j ∧
      OuterReading Q e o F' (Ψ e) x x i ∧ OuterReading Q e o G' (Ψ f) x x j := by
  obtain ⟨y,xy⟩ := kr.total x
  obtain ⟨z,xz⟩ := ks.total x
  obtain ⟨u,yu⟩ := (particle_span w kc two three (coupled.2.1 y) x).1
  obtain ⟨v,zv⟩ := (particle_span w kc two three (coupled.2.1 z) x).1
  obtain ⟨n,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have resolve {P : X → X → X → Prop} (ok : Coupling Q e o t K P)
      (left : P y x u) (right : P z x v) :
      ∃ i j A B, OuterReading Q e o F' (P e) x x i ∧ OuterReading Q e o G' (P f) x x j ∧
        IntrinsicSum Q i j n ∧ am_mul Q e o a i A ∧ am_mul Q e o b j B ∧ IntrinsicSum Q A B u := by
    obtain ⟨c,read⟩ := (particle_primitive_label w kc two three).mp (((select _).mp ok).1 x)
    have xn : P x x n := (read x n).mpr
      (ap_add w ((read y u).mp left) ((read z v).mp right) (back x y z xy xz) uv)
    have expand := particle_coupling_expand w kc lp two three select first second ok
    obtain ⟨d,h,xd,xh,i,j,⟨m,xm,dm⟩,⟨k,xk,hk⟩,ij⟩ := (expand x x n).mp xn
    obtain ⟨p,yp⟩ := (particle_span w kc two three pf.1 y).1
    obtain ⟨q,yq⟩ := (particle_span w kc two three pg.1 y).1
    obtain ⟨A,pm,_⟩ := am_total w (particle_section_aligned w kc pf.1 yp) m
    obtain ⟨B,qk,_⟩ := am_total w (particle_section_aligned w kc pg.1 yq) k
    obtain ⟨s,ab⟩ := (an_group w).reversible.toProbeSum.total A B
    have ys := (expand y x s).mpr ⟨p,q,yp,yq,A,B,⟨m,xm,pm⟩,⟨k,xk,qk⟩,ab⟩
    exact ⟨i,j,A,B,⟨d,m,xd,xm,dm⟩,⟨h,k,xh,xk,hk⟩,ij,
      particle_reassociate w (fr x y d p xy xd yp) dm pm,
      particle_reassociate w (gr x y h q xy xh yq) hk qk,
      (ag_rows w am_refl am_refl (particle_section_single w kc two three (ok.2.1 y) ys left)).mp ab⟩
  obtain ⟨i,j,_,_,ff,gg,ij,ai,bj,ab⟩ := resolve coupled yu zv
  obtain ⟨l,m,_,_,ff',gg',lm,al,bm,cd⟩ := resolve other ((dr x y xy u).mp yu) ((ds x z xz v).mp zv)
  obtain ⟨il,jm⟩ := particle_trace_cancel w (particle_factor_six w ph).2.2.2.1 ai bj al bm ij lm ab cd
  have transfer {D' H' : X → X → Prop} {l i : X}
      (pd : PowerSpace Q e o K e D') (hp : PowerSpace Q e o K r H')
      (dl : OuterReading Q e o D' H' x x l) (li : SameRow Q l i) :
      OuterReading Q e o D' H' x x i := by
    obtain ⟨d,h,xd,xh,dh⟩ := dl
    have sm := ((particle_power_space w kc lp r).2.1.1 d H'
      (particle_section_aligned w kc pd.1 xd) hp).1
    obtain ⟨h',xh',dh'⟩ := particle_section_rows w kc sm (x:=x) (y:=l) ⟨h,xh,dh⟩ li
    exact ⟨d,h',xd,xh',dh'⟩
  have pq := ((select _).mp other).2
  exact ⟨i,j,ff,gg,transfer pf (pq e) ff' (am_rev il),transfer pg (pq f) gg' (am_rev jm)⟩

#print axioms particle_probe_parts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
