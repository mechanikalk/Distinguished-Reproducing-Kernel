import BCdBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Equality of indices determines the prime, its predecessor, the
    grid count and the layer value. Cancel the common grid count. -/
theorem bcd_same (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (good : BCdGood Q e o A B h G t g)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : SameRow Q d n)
    (left : BCdCredit Q e o A B G t l k d u) (right : BCdCredit Q e o A B G t l k n v) :
    SameRow Q u v := by
  rcases left with ⟨no,uo⟩|⟨keep,p,i,a,y,N,hp,pa,pd,dy,Np,pay⟩
  · rcases right with ⟨_,vo⟩|⟨ok,q,j,b,z,E,hq,qb,qn,_⟩
    · exact am_trans uo (am_rev vo)
    rcases no with miss|miss
    · exact (miss (bnp_power_move w (am_rev dn) (bcd_power w hq qb qn))).elim
    exact (miss ((bsp_avoid_move w dn).mpr ok)).elim
  rcases right with ⟨no,_⟩|⟨_,q,j,b,z,E,hq,qb,qn,nz,Eq,paid⟩
  · rcases no with miss|miss
    · exact (miss (bnp_power_move w dn (bcd_power w hp pa pd))).elim
    exact (miss ((bsp_avoid_move w dn).mp keep)).elim
  obtain ⟨r,ir⟩ := (an_group w).reversible.toProbeSum.total i e
  have pq := bnp_power_prime w hp (rpow_succ pa ir pd) hq
    ⟨b,bmo_count w hq.1 qb,am_move w qn am_refl am_refl (am_rev dn)⟩
  obtain ⟨R,_,_,one⟩ := bu_count w hA hB hp
  have NE := am_trans (am_rev (one p N am_refl Np)) (one q E pq Eq)
  rcases pay with ⟨no,uo⟩|⟨yes,s,α,γ,η,ys,la,ua,Nγ,ks⟩ <;>
    rcases paid with ⟨miss,vo⟩|⟨hit,r,β,δ,θ,zr,lb,vb,Eδ,kr⟩
  · exact am_trans uo (am_rev vo)
  · exact (no (cd_move w hit (am_rev NE) am_refl)).elim
  · exact (miss (cd_move w yes NE am_refl)).elim
  have nN := ((good p hp (keep p hp ⟨a,bmo_count w hp.1 pa,pd⟩)).2 N Np).2.1
  have yz := data.2.2 d n y z hd nd dn dy nz
  have sr := (an_group w).cancel ((ag_rows w yz am_refl am_refl).mp ys) zr dn
  have ab := (am_cancel w hp.2.1 pd (am_move w qn (am_rev pq) am_refl am_refl)).mpr dn
  have γδ := (am_cancel w nN Nγ (am_move w Eδ (am_rev NE) am_refl am_refl)).mpr
    (am_congr w ks kr am_refl sr)
  exact (an_group w).cancel (an_swap w ((ag_rows w am_refl (am_congr w la lb am_refl ab)
    am_refl).mp ua)) (an_swap w vb) γδ

#print axioms bcd_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
