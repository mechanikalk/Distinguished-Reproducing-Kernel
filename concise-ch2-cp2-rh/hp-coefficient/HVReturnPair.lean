import HVPort
import HVEnd
import HVArea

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

variable {U V H G Y Z J R₀ R₁ : X}
variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

variable {J₀ : ((X → X → X) × α × α) → Prop}
variable {H₀ : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

variable {Φ Ρ Ψ Ω Δ Λ Ξ Γ : ((X → X → X) × α × α) → X}

/-- The first input is the endpoint in the second slot. The new
    pair starts blank, so this traversal reads the second column
    and its first coefficient. -/
theorem hv_second (w : rw_marked Q e o f M D P) (nq : ¬ SameRow Q q o)
    (qx : am_mul Q e o q x a) (qx' : am_mul Q e o q x' b)
    (mix : HVMix Q e o o q o o u v U V a b) :
    SameRow Q x v ∧ SameRow Q x' V := by
  obtain ⟨⟨_,_,ou,qv,add⟩,r,s,⟨_,_,oU,qV,add'⟩,⟨_,_,ou',ov,both⟩,rs⟩ := mix
  have null : ∀ {u v}, am_mul Q e o o u v → SameRow Q v o :=
    fun {_ _} val => (am_zero w val).mpr (.inl am_refl)
  have so := am_trans (am_rev ((rc_add_zero w (null ov)).mp both)) (null ou')
  exact ⟨(am_cancel w nq qx qv).mpr (am_rev ((rc_add_zero w (null ou)).mp (an_swap w add))),
    (am_cancel w nq qx' qV).mpr (am_rev (am_trans
      ((rc_add_zero w (null oU)).mp (an_swap w add')) ((rc_add_zero w so).mp rs)))⟩

theorem hv_move (w : rw_marked Q e o f M D P)
    (ax : SameRow Q a x) (ax' : SameRow Q a' x')
    (mix : HVMix Q e o a b a' b' u v U V y y') : HVMix Q e o x b x' b' u v U V y y' := by
  obtain ⟨⟨_,_,au,bv,one⟩,r,s,⟨_,_,aU,bV,two⟩,⟨_,_,cu,dv,three⟩,sum⟩ := mix
  exact ⟨⟨_,_,am_move w au ax am_refl am_refl,bv,one⟩,r,s,
    ⟨_,_,am_move w aU ax am_refl am_refl,bV,two⟩,
    ⟨_,_,am_move w cu ax' am_refl am_refl,dv,three⟩,sum⟩

/-- Keep the old comparison and the two changed boundary readings
    on one realization. The initial pair is fixed. -/
def HVReturnPair (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop) (z q c t x : X)
    (Φ Ρ : ((X → X → X) × α × α) → X) : Prop :=
  HRFixed Q e o I F ι A z q c x Φ Ρ ∧
    ∃ x' y' j' Ψ Ω, HRRun Q e o I F ι A z Φ o t x' y' j' Ψ Ω ∧
      SameRow Q y' o ∧ SameRow Q j' o

theorem hv_runs (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (walk : HVWalk Q e o i z q u h v g U H V G)
    (port : HVPort Q e o I F A z q u h v g U H V G)
    (ug : IntrinsicSum Q u g c) (UG : IntrinsicSum Q U G t) :
    ∃ x Φ Ρ, HRFixed Q e o I F ι A z q c x Φ Ρ ∧ SameRow Q x v ∧
      ∃ x' y' j' Ψ Ω, HRRun Q e o I F ι A z Φ o t x' y' j' Ψ Ω ∧
        SameRow Q x' V ∧ SameRow Q y' o ∧ SameRow Q j' o := by
  obtain ⟨ga,nq,ru,_,rv,_,rU,_,rV,_,m,s,norm,_,area,one,two⟩ := hv_area w hi walk
  have rq := gaussian_axis w ga
  have zero := am_null w
  obtain ⟨x,k,x',k',φ,ρ,ψ,σ,lo,lo',first⟩ := port o q o o zero rq zero zero
  obtain ⟨_,qx,_⟩ := am_total w rq x
  obtain ⟨_,qk,_⟩ := am_total w rq k
  obtain ⟨_,qx',_⟩ := am_total w rq x'
  obtain ⟨_,qk',_⟩ := am_total w rq k'
  obtain ⟨pos,flux⟩ := first _ _ _ _ qx qk qx' qk'
  obtain ⟨xv,xV⟩ := hv_second w nq qx qx' pos
  obtain ⟨kg,kG⟩ := hv_second w nq qk qk' flux
  obtain ⟨b,ub,_⟩ := (an_group w).inverse u
  obtain ⟨b',Ub,_⟩ := (an_group w).inverse U
  have bc := (ag_rows w am_refl am_refl (am_rev kg)).mp (an_swap w (ro_back w (an_swap w ug) ub))
  have bt := (ag_rows w am_refl am_refl (am_rev kG)).mp (an_swap w (ro_back w (an_swap w UG) Ub))
  obtain ⟨y,j,y',j',φ₁,ρ₁,ψ₁,σ₁,high,high',second⟩ :=
    port x b x' b' lo.2.2.1 (az_diff_axis w ru zero ub) lo'.2.2.1 (az_diff_axis w rU zero Ub)
  obtain ⟨_,qy,_⟩ := am_total w rq y
  obtain ⟨_,qj,_⟩ := am_total w rq j
  obtain ⟨_,qy',_⟩ := am_total w rq y'
  obtain ⟨_,qj',_⟩ := am_total w rq j'
  obtain ⟨pos',flux'⟩ := second _ _ _ _ qy qj qy' qj'
  obtain ⟨yo,mj,yo',jo'⟩ := hv_end w rv rV ru rU ub Ub area one two
    (hv_move w xv xV pos') (hv_move w xv xV flux')
  exact ⟨x,HKPut φ φ₁,HKPut ρ ρ₁,⟨y,j,⟨k,b,lo,bc,high⟩,(hq_end w nq norm qy qj).mpr ⟨yo,mj⟩⟩,xv,
    x',y',j',HKPut ψ ψ₁,HKPut σ σ₁,⟨k',b',lo',bt,high'⟩,xV,
    ((am_zero w qy').mp yo').resolve_left nq,((am_zero w qj').mp jo').resolve_left nq⟩

theorem hv_both (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (walk : HVWalk Q e o i z q u h v g U H V G)
    (port : HVPort Q e o I F A z q u h v g U H V G)
    (ug : IntrinsicSum Q u g c) (UG : IntrinsicSum Q U G t) :
    ∃ x Φ Ρ, HVReturnPair Q e o I F ι A z q c t x Φ Ρ := by
  obtain ⟨x,Φ,Ρ,fixed,_,x',y',j',Ψ,Ω,run,_,yo,jo⟩ := hv_runs (ι:=ι) w hi walk port ug UG
  exact ⟨x,Φ,Ρ,fixed,x',y',j',Ψ,Ω,run,yo,jo⟩

/-- At a self-adjoint shift, including a blank midpoint, the
    difference of the two arithmetic products is the positive mass. -/
theorem hv_mass (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ready : HKReady Q e o I F ι A) (twin : HQTwin Q e o I F ι A J₀ H₀ N)
    (star : am_star Q e o z z) (walk : HVWalk Q e o i z q u h v g U H V G)
    (port : HVPort Q e o I F A z q u h v g U H V G)
    (ug : IntrinsicSum Q u g c) (UG : IntrinsicSum Q U G t) :
    ∃ x Φ Ρ m l r, HVReturnPair Q e o I F ι A z q c t x Φ Ρ ∧ SameRow Q x v ∧
      HRPair Q e o H₀ Φ Φ m ∧ ro_positive Q e o m ∧ ap_value Q e o t v l ∧
      ap_value Q e o V c r ∧ IntrinsicSum Q r m l := by
  obtain ⟨x,Φ,Ρ,fixed,xv,x',y',j',Ψ,Ω,run,xV,yo,jo⟩ := hv_runs (ι:=ι) w hi walk port ug UG
  obtain ⟨m,pm⟩ := hr_pair_total w twin.1 Φ Φ
  have pos := hr_positive w ready twin.2.1 twin.1 (hv_area w hi walk).2.1 fixed pm
  obtain ⟨y,j,base,last⟩ := id fixed
  have head := ready.2.2.1
  have split := twin.2.2.1
  obtain ⟨l,r,k,a,tl,vr,yk,rk,am⟩ := hr_compare w twin.1 star
    (hr_field w head split base) last.1 (hr_field w head split run) pm
  have ko := ap_unique w (ap_compat w yk yo am_refl am_refl) (ap_zero w j)
  exact ⟨x,Φ,Ρ,m,l,r,⟨fixed,x',y',j',Ψ,Ω,run,yo,jo⟩,xv,pm,pos,
    ap_compat w tl am_refl (am_trans (hr_mid head base) xv) am_refl,
    ap_compat w vr (am_trans (hr_mid head run) xV) am_refl am_refl,
    (ag_rows w ((rc_add_zero w ko).mp rk) am_refl am_refl).mpr am⟩

#print axioms hv_second
#print axioms hv_move
#print axioms HVReturnPair
#print axioms hv_runs
#print axioms hv_both
#print axioms hv_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
