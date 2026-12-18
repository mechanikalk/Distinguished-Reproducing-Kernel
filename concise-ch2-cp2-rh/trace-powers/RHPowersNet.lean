import RHPowersDistance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- A finite trace zero at p^k with 2 k N(r−s) ≤ 1. The last
    two relations witness the nonnegative slack in this inequality. -/
def PowerApproximation (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (p n k s : X) : Prop :=
  ∃ r c z q h u v y, PrimeBand Q e o n r ∧ Critical Q e o r ∧
    Casimir Q e o r c ∧ IntrinsicSum Q c e z ∧
    rpow_at Q e o p k q ∧ PathTrace Q e o S K L z q o ∧
    RadialGram Q e o true s r h ∧ am_mul Q e o k h u ∧
    IntrinsicSum Q u u v ∧ ro_real_square Q e o y ∧ IntrinsicSum Q v y e

/-- Transport a phase approximation to the parameter on the original pair. -/
theorem powers_net (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (band : PrimeBand Q e o n s) (ee : IntrinsicSum Q e e t) (ck : rc_count Q e o k)
    (all : ∀ u, NormAt Q e o u e → DyadicPhase Q e o t k u) :
    PowerApproximation Q e o S K L p n k s := by
  obtain ⟨ne,b,pb,bb⟩ := powers_norm w hi hp pn
  have rs : Aligned Q e s := by
    obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,pr,_⟩,_⟩ := band
    exact ad_axis w pr
  obtain ⟨u,x,m,A,ι,d,a,nu,ux,xm,pa,aa,turn,ia,sa,ad⟩ := powers_chart w ne pb bb band
  obtain ⟨v,T,l,N,y,g,nv,ht,vk,vl,ln,kn,pg,yg⟩ := all u nu
  obtain ⟨Y,f',B,vy,yb,pB,bb'⟩ := powers_length w ne pb bb nv
  obtain ⟨r,b',j,c,z,rr,ib,rb,bj,cs,shift,mz,line⟩ := powers_point w turn pB bb'
  obtain ⟨band',q,pq,path⟩ := powers_zero w hi eq k' l' hp pn pb bb nv vy yb mz cs shift ht vk
  obtain ⟨δ,ab⟩ := (an_group w).reversible.onto A B
  have sd := ro_difference w (ro_self w pa.1) (ro_self w pB.1) ab
  obtain ⟨j',dd,_⟩ := am_total w (am_star_axis w sd) δ
  obtain ⟨R,pr,lr⟩ := powers_contract w pa pB aa bb' xm yb (az_difference w ux vy vl) ln ab dd
  obtain ⟨h,H,dist,th,tl⟩ := powers_distance w ee turn rs rr sa ad rb bj ia ib ab sd dd
  obtain ⟨U,V,W,kh,uu,pw,vw⟩ := powers_shrink w ee ck th tl pr lr kn pg yg
  exact ⟨r,c,z,q,h,U,V,W,band',line,cs,shift,pq,path,dist,kh,uu,pw,vw⟩

/-- At each depth a single exponent works for every prime and every
    parameter with adjoint roots. The construction uses recovered counts. -/
theorem powers_family (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ee : IntrinsicSum Q e e t) (cj : rc_count Q e o j) :
    ∃ k, rc_count Q e o k ∧ rpow_at Q e o t j k ∧
      ∀ p n s, PrimeEquation Q e o i p → NormAt Q e o p n → PrimeBand Q e o n s →
        PowerApproximation Q e o S K L p n k s := by
  obtain ⟨k,ck,tk,all⟩ := powers_phases w hi ee cj
  exact ⟨k,ck,tk,fun _ _ _ hp pn band => powers_net w hi eq k' l' hp pn band ee ck all⟩

#print axioms PowerApproximation
#print axioms powers_net
#print axioms powers_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
