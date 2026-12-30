import ParticleRotationReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f : X}
variable {R' U' V' W' : X → X → Prop}

/-- Evaluating R(U + V) = U + Id at Ux and Vx cancels the two
    opposite mixed products. The resulting formula for twice Rx
    uses only the sums in the original table. -/
theorem particle_covariance_formula (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (ku : TableAction K U')
    (kv : TableAction K V') (kw : TableAction K W')
    (sqU : ∀ x y z, U' x y → U' y z → IntrinsicSum Q x z o)
    (sqV : ∀ x y z, V' x y → V' y z → IntrinsicSum Q x z o)
    (prod : ∀ x v h, V' x v → U' v h → W' x h)
    (anti : ∀ x u v p q, U' x u → V' x v → V' u p → U' v q → IntrinsicSum Q p q o)
    (law : ∀ x u v p q y, U' x u → V' x v → R' u p → R' v q →
      IntrinsicSum Q p q y → IntrinsicSum Q u x y) :
    ∀ x y u v h, R' x y → U' x u → V' x v → W' x h →
      ∃ p q d, IntrinsicSum Q y y p ∧ IntrinsicSum Q u v q ∧
        IntrinsicSum Q q h d ∧ IntrinsicSum Q p d x := by
  intro x y u v h xy xu xv xh
  obtain ⟨t,ut⟩ := ku.total u
  obtain ⟨k,uk⟩ := kv.total u
  obtain ⟨l,vl⟩ := kv.total v
  obtain ⟨m,vm⟩ := ku.total v
  have xt := sqU _ _ _ xu ut
  have lt := an_unique w (sqV _ _ _ xv vl) xt
  have vt := kv.respects am_refl ((hs_point_rows w kc lp l t).2.mp lt) vl
  have mh := (hs_action_linear w kc lp kw).2.1 (prod _ _ _ xv vm) xh
  have vh := ku.respects am_refl ((hs_point_rows w kc lp m h).2.mp mh) vm
  have kh := anti _ _ _ _ _ xu xv uk vh
  obtain ⟨a,ta⟩ := kr.total t
  obtain ⟨b,kb⟩ := kr.total k
  obtain ⟨c,hc⟩ := kr.total h
  obtain ⟨g,neg⟩ := (an_group w).reversible.onto e o
  obtain ⟨_,_,_,linear⟩ := hs_action_linear w kc lp kr
  have ya := (an_left w neg).mp (linear xy ta (sign_mul w neg xt))
  have bc := (an_left w neg).mp (linear kb hc (sign_mul w neg kh))
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨r,ab⟩ := add a b
  obtain ⟨s,ca⟩ := add c a
  have tu := law u t k a b r ut uk ta kb ab
  have hv := law v h t c a s vh vt hc ta ca
  obtain ⟨p,yy⟩ := add y y
  obtain ⟨D,aa⟩ := add a a
  have pD := raq_neg_add w ya ya yy aa
  have rs := raq_medial w aa bc ab (an_swap w ca) (zero D).2
  obtain ⟨q,uv⟩ := add u v
  obtain ⟨d,qh⟩ := add q h
  obtain ⟨i,th⟩ := add t h
  have iq := raq_medial w tu hv th uv rs
  have td := az_rotate w th (an_swap w qh) iq
  have dx := ro_back w (an_swap w td) (an_swap w xt)
  exact ⟨p,q,d,yy,uv,qh,az_rotate w pD dx (zero x).1⟩

#print axioms particle_covariance_formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
