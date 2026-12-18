import RHPowersPath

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

/-- Every split with the prescribed sum and product gives the same
    sum of powers, even if the two roots or their names coincide. -/
theorem powers_symmetric (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q α β t) (prod : am_mul Q e o α β n)
    (ak : rpow_at Q e o α k A) (bk : rpow_at Q e o β k B) (sum : IntrinsicSum Q A B h)
    (cd : IntrinsicSum Q c d t) (mul : am_mul Q e o c d n)
    (ck : rpow_at Q e o c k C) (dk : rpow_at Q e o d k E) :
    IntrinsicSum Q C E h := by
  have group := an_group w
  rcases repeat_split w cd ab mul prod with ca|cb
  · have db := group.cancel ((ag_rows w ca am_refl am_refl).mp cd) ab am_refl
    exact (ag_rows w (rpow_congr w ak ck (am_rev ca) am_refl)
      (rpow_congr w bk dk (am_rev db) am_refl) am_refl).mp sum
  have da := group.cancel ((ag_rows w cb am_refl am_refl).mp cd) (an_swap w ab) am_refl
  exact (ag_rows w (rpow_congr w bk ck (am_rev cb) am_refl)
    (rpow_congr w ak dk (am_rev da) am_refl) am_refl).mp (an_swap w sum)

theorem powers_trace (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (az : Aligned Q e z)
    (nz : IntrinsicSum Q n z j) (je : IntrinsicSum Q j e t)
    (sum : IntrinsicSum Q α β t) (prod : am_mul Q e o α β n)
    (ak : rpow_at Q e o α k A) (bk : rpow_at Q e o β k B) (ab : IntrinsicSum Q A B h) :
    ∃ q, rpow_at Q e o p k q ∧ PathTrace Q e o S K L z q h := by
  obtain ⟨a,r,ea,ar,rz⟩ := powers_factor w nz je sum prod
  obtain ⟨γ,ag,_⟩ := (an_group w).inverse α
  have rb := az_diff_axis w (ad_axis w prod)
    (an_sum_axis w (an_sum_axis w (norm_aligned w pn) az nz) am_unit je) sum
  obtain ⟨q,u,H,v,g,A',B',pq,col,αk,βk,flux,cu⟩ :=
    powers_columns w hi eq k' l' hp pn az ea prod ar rz rb ag (rpow_count ak)
  have ht := (ag_rows w (rpow_unique w ak αk) (rpow_unique w bk βk) am_refl).mp ab
  exact ⟨q,pq,u,H,v,g,col,powers_diagonal w ea ag flux cu ht⟩

/-- For every shift and internal count, recover both roots and an
    actual trace at p^k, with the same value for every split. -/
theorem powers_repeat (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (az : Aligned Q e z)
    (ck : rc_count Q e o k) :
    ∃ j t α β A B q h, IntrinsicSum Q n z j ∧ IntrinsicSum Q j e t ∧
      IntrinsicSum Q α β t ∧ am_mul Q e o α β n ∧
      rpow_at Q e o α k A ∧ rpow_at Q e o β k B ∧ IntrinsicSum Q A B h ∧
      rpow_at Q e o p k q ∧ PathTrace Q e o S K L z q h ∧
      ∀ c d U V, IntrinsicSum Q c d t → am_mul Q e o c d n →
        rpow_at Q e o c k U → rpow_at Q e o d k V → IntrinsicSum Q U V h := by
  have rn := norm_aligned w pn
  obtain ⟨j,rj,nz,_⟩ := ah_sum w rn az
  obtain ⟨t,rt,je,_⟩ := ah_sum w rj am_unit
  obtain ⟨α,β,rb,ab,prod⟩ := interval_roots w rn rt
  obtain ⟨A,_,ak,_⟩ := rpow_total w (ad_axis w prod) ck
  obtain ⟨B,_,bk,_⟩ := rpow_total w rb ck
  obtain ⟨h,sum⟩ := (an_group w).reversible.toProbeSum.total A B
  obtain ⟨q,pq,path⟩ := powers_trace w hi eq k' l' hp pn az nz je ab prod ak bk sum
  exact ⟨j,t,α,β,A,B,q,h,nz,je,ab,prod,ak,bk,sum,pq,path,
    fun _ _ _ _ => powers_symmetric w ab prod ak bk sum⟩

#print axioms powers_symmetric
#print axioms powers_trace
#print axioms powers_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
