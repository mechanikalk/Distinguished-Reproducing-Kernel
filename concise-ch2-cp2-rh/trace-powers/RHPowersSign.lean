import RHPowersTrace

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

/-- If A+B=2t, the smaller summand lies below t by exactly the
    amount by which the larger exceeds it. -/
theorem powers_balance (w : rw_marked Q e o f M D P)
    (pa : ro_real_square Q e o A) (pt : ro_real_square Q e o t)
    (ab : IntrinsicSum Q A B x) (tt : IntrinsicSum Q t t x) :
    ∃ r, ro_real_square Q e o r ∧
      ((IntrinsicSum Q A r t ∧ IntrinsicSum Q t r B) ∨
       (IntrinsicSum Q B r t ∧ IntrinsicSum Q t r A)) := by
  have group := an_group w
  obtain ⟨p,ap⟩ := group.reversible.onto A t
  obtain ⟨_,tp⟩ := group.reversible.toProbeSum.total t p
  have eq := group.cancel (az_rotate w ap (an_swap w tp) tt) ab am_refl
  have tp' := (ag_rows w am_refl am_refl eq).mp tp
  rcases ro_trichotomy w (ro_difference w (ro_self w pa) (ro_self w pt) ap) with h|pp|⟨r,pr,g⟩
  · exact ⟨p,ro_transport w ro_zero (am_rev h),.inl ⟨ap,tp'⟩⟩
  · exact ⟨p,pp.1,.inl ⟨ap,tp'⟩⟩
  exact ⟨r,pr.1,.inr ⟨ro_back w tp' g,ro_back w ap g⟩⟩

/-- Choose a sign by the two squared distances to the target.
    This preserves the square of the candidate phase. -/
theorem powers_sign (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e t) (nu : NormAt Q e o u e) (nv : NormAt Q e o v e)
    (vv : am_mul Q e o v v V) :
    ∃ η d g A B r, am_mul Q e o η η V ∧ NormAt Q e o η e ∧
      IntrinsicSum Q η d u ∧ IntrinsicSum Q u η g ∧ NormAt Q e o d A ∧ NormAt Q e o g B ∧
      ro_real_square Q e o r ∧ IntrinsicSum Q A r t ∧ IntrinsicSum Q t r B := by
  have group := an_group w
  obtain ⟨_,su,_⟩ := id nu
  have ru := am_star_axis w su
  have rv := ad_axis w vv
  obtain ⟨g,rg,ug,_⟩ := ah_sum w ru rv
  obtain ⟨d,vd⟩ := group.reversible.onto v u
  obtain ⟨A,da⟩ := scalar_norm w (az_diff_axis w rv ru vd)
  obtain ⟨B,gb⟩ := scalar_norm w rg
  obtain ⟨_,tt⟩ := group.reversible.toProbeSum.total t t
  have ab := an_swap w (interval_parallelogram w nu nv ug vd gb da ee tt)
  obtain ⟨r,pr,le⟩ := powers_balance w (ro_diag w (norm_pair_axis w da))
    (ro_add w (ro_unit w).1 (ro_unit w).1 ee) ab tt
  rcases le with ⟨ar,tr⟩|⟨br,tr⟩
  · exact ⟨v,d,g,A,B,r,vv,nv,vd,ug,da,gb,pr,ar,tr⟩
  obtain ⟨η,vη,_⟩ := group.inverse v
  have neg : hs_sign Q o false v η := vη
  have ηη := signed_product_cancel w rv rv vv neg neg
  obtain ⟨j,sv,vj⟩ := nv
  obtain ⟨k,jk,_⟩ := group.inverse j
  obtain ⟨h,_,ηh,_⟩ := am_star_total w (ad_axis w ηη)
  obtain ⟨_,jh⟩ := group.reversible.toProbeSum.total j h
  have jo := am_star_congr w (ap_star_add w sv ηh vη jh) am_star_zero am_refl
  have hk := group.cancel jh jk jo
  have sk := am_star_move w ηh am_refl hk
  have nk : hs_sign Q o false j k := jk
  have ηk := signed_product_cancel w rv (am_star_axis w (am_star_rev w sv)) vj neg nk
  exact ⟨η,g,d,B,A,r,ηη,⟨k,sk,ηk⟩,an_swap w (ro_back w ug vη),
    ro_back w (an_swap w vd) vη,gb,da,pr,br,tr⟩

#print axioms powers_balance
#print axioms powers_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
