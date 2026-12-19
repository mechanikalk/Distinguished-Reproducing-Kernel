import HWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i p n a c x y m z u h U H X₁ J Y K U₁ H₁ V₁ G₁ : X}

/-- The last prime acts on the original and changed columns of one prefix. -/
def HXLast (Q : X → X → Prop) (e o i z m X₁ J Y K U₁ H₁ V₁ G₁ : X) : Prop :=
  (m = e ∧ X₁ = e ∧ J = o ∧ Y = o ∧ K = e ∧ U₁ = o ∧ H₁ = o ∧ V₁ = o ∧ G₁ = o) ∨
    ∃ b p n u h v g U H V G, Gaussian Q e o i b ∧ HVWalk Q e o i z b u h v g U H V G ∧
      PrimeEquation Q e o i p ∧ am_mul Q e o p b m ∧ NormAt Q e o p n ∧
      HVStep Q e o z n u h U H X₁ J U₁ H₁ ∧ HVStep Q e o z n v g V G Y K V₁ G₁

theorem hx_peel (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (walk : HVWalk Q e o i z m X₁ J Y K U₁ H₁ V₁ G₁) :
    Gaussian Q e o i m ∧ HXLast Q e o i z m X₁ J Y K U₁ H₁ V₁ G₁ := by
  suffices HVWalk Q e o i z m X₁ J Y K U₁ H₁ V₁ G₁ ∧ Gaussian Q e o i m ∧
      HXLast Q e o i z m X₁ J Y K U₁ H₁ V₁ G₁ from this.2
  refine walk (fun m x j y k U H V G => HVWalk Q e o i z m x j y k U H V G ∧
    Gaussian Q e o i m ∧ HXLast Q e o i z m x j y k U H V G)
    ⟨fun _ start _ => start,(unit_one w hi).1,.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩ ?_
  rintro b u h v g U H V G p m n x j y k X₁ J Y K ⟨prev,hb,_⟩ hp pb pn one two
  exact ⟨fun R start step =>
      step b u h v g U H V G p m n x j y k X₁ J Y K (prev R start step) hp pb pn one two,
    gaussian_mul w hi hp.1 hb pb,.inr ⟨b,p,n,u,h,v,g,U,H,V,G,hb,prev,hp,pb,pn,one,two⟩⟩

theorem hx_start (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (walk : HVWalk Q e o i z m X₁ J Y K U₁ H₁ V₁ G₁) (unit : LatticeUnit Q e o i m) :
    m = e ∧ X₁ = e ∧ J = o ∧ Y = o ∧ K = e ∧ U₁ = o ∧ H₁ = o ∧ V₁ = o ∧ G₁ = o := by
  rcases (hx_peel w hi walk).2 with start|⟨_,_,_,_,_,_,_,_,_,_,_,hb,_,hp,pb,_⟩
  · exact start
  exact (hp.2.2.1 ((associate_unit w).mpr (product_unit w hi hp.1 hb pb unit).1)).elim

/-- Changing the name of the norm leaves both updates intact. -/
theorem hx_norm (w : rw_marked Q e o f M D P) (mn : SameRow Q m n)
    (step : HVStep Q e o z m u h U H X₁ J U₁ H₁) :
    HVStep Q e o z n u h U H X₁ J U₁ H₁ := by
  obtain ⟨⟨a,b,zu,ha,mu,bj⟩,r,hu,c,d,zU,rc,mU,dh⟩ := step
  exact ⟨⟨a,b,zu,ha,am_move w mu mn am_refl am_refl,bj⟩,
    r,hu,c,d,zU,rc,am_move w mU mn am_refl am_refl,dh⟩

/-- At a prime power, removing the actual last edge gives a walk to an
    associate of the preceding power. The same norm acts on all four columns. -/
theorem hx_strip (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (inc : IntrinsicSum Q a e c) (px : am_mul Q e o p x y)
    (ym : Associate Q e o i y m) (walk : HVWalk Q e o i z m X₁ J Y K U₁ H₁ V₁ G₁) :
    ∃ b u h v g U H V G, Associate Q e o i x b ∧ HVWalk Q e o i z b u h v g U H V G ∧
      HVStep Q e o z n u h U H X₁ J U₁ H₁ ∧ HVStep Q e o z n v g V G Y K V₁ G₁ := by
  rcases (hx_peel w hi walk).2 with ⟨rfl,_⟩|⟨b,r,t,u,h,v,g,U,H,V,G,hb,prev,hr,rb,rt,one,two⟩
  · have unit := (associate_unit w).mp (associate_back w ym)
    exact (prime_misses_unit w hi hp unit ⟨x,(hj_factors w hi hp pow).1,px⟩).elim
  have pair := hj_predecessor w hi hp pow inc px ym hr hb rb
  have tn := norm_unique w rt (hj_same_norm w hi pn hr.1 pair.1)
  exact ⟨b,u,h,v,g,U,H,V,G,pair.2,prev,hx_norm w tn one,hx_norm w tn two⟩

#print axioms HXLast
#print axioms hx_peel
#print axioms hx_start
#print axioms hx_norm
#print axioms hx_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
