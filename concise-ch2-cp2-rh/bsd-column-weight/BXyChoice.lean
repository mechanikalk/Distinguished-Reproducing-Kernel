import BXyForce
import BXyScale
import BXqAlternative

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The original, signed, uncut totals are tested against a
    prescribed constant and cutoff. The excluded primes affect
    only the sum of negative prime-power weights. -/
theorem bxy_choice (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (two : IntrinsicSum Q e e p) (hK : rc_count Q e o N) (hJ : rc_count Q e o J) :
    BWsHit Q e o (BSpRough Q e o g (BUCoeff Q e o A B h)) p ∨
      BXqSpike Q e o (BUCoeff Q e o A B h) N J := by
  have data := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have path : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  obtain ⟨B',hB',pad⟩ := bxq_pad w data hK hJ
  obtain ⟨E,hE,transfer⟩ := bxq_transfer w hA hB mask hg ng hB'
  obtain ⟨d,hd,_,high⟩ := bxy_upper w (bsp_rough_data w data hg ng) hE
  obtain ⟨t,ht,nt,scale⟩ := bxy_scale w hA hB mask nh hg ng two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,four⟩ := plus p p
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  obtain ⟨b,hb,qt⟩ := cd_mul w hq ht
  obtain ⟨z,hz,qb⟩ := cd_mul w hq hb
  obtain ⟨c,hc,dz⟩ := cd_mul w hd hz
  obtain ⟨j,cc⟩ := plus c c
  obtain ⟨k,hk,qj⟩ := cd_mul w hq (count_add w hc hc cc)
  obtain ⟨a,ka⟩ := plus k e
  rcases scale a (rc_succ hk ka) with hit|⟨s,hs,ns,cover⟩
  · exact .inl hit
  rcases bxy_force w data one fac hg ng hs ns ht nt two four qt qb hd dz cc qj ka
      cover high with hit|⟨n,hn,fail⟩
  · exact .inl hit
  obtain ⟨m,x,r,v,hm,nm,Jm,_,read,sq,kr,bad⟩ :=
    pad n hn (fun ok => fail (transfer n ok))
  exact .inr ⟨m,x,r,v,hm,nm,Jm,read,sq,kr,bad⟩

#print axioms bxy_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
