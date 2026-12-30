import RHNormDifference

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

variable {α β γ δ ι κ ρ τ σ ω μ θ η ξ ψ φ : X}

theorem norm_hit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) (sign : Bool)
    (nk : ¬ SameRow Q k o) (ab : am_mul Q e o a b k)
    (aa : NormAt Q e o a τ) (ka : IntrinsicSum Q k α τ) :
    PencilHit Q e o f sign a b ↔ α = o := by
  obtain ⟨u,au,mul⟩ := aa
  have na := fun z => nk ((am_zero w ab).mpr (.inl z))
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).2
  refine (hit_iff w pin sign (ad_axis w ab)).trans ?_
  constructor
  · intro star
    have eq := am_congr w mul ab am_refl (am_star_congr w au star am_refl)
    exact pin (rw_exact pin (am_null w)) ((an_group w).cancel ka zero eq)
  rintro rfl
  exact am_star_move w au am_refl ((am_cancel w na mul ab).mpr ((an_group w).single ka zero))

/-- At n=2 the product of the two signed norm errors equals N(x)
    times the raw bisector polynomial. All quantities are constructed. -/
def SignedTen (Q : X → X → Prop) (e o f h k v p y l x a b c d : X) : Prop :=
  ∃ ξ τ σ α β r z, NormAt Q e o x ξ ∧ ro_positive Q e o ξ ∧
    NormAt Q e o a τ ∧ NormAt Q e o c σ ∧
    IntrinsicSum Q k α τ ∧ IntrinsicSum Q k β σ ∧
    BisectorValue Q e o true e h y l v p r ∧ am_mul Q e o α β z ∧ am_mul Q e o ξ r z ∧
    ∀ sign, (PencilHit Q e o f sign a b ↔ α = o) ∧ (PencilHit Q e o f sign c d ↔ β = o)

theorem twice_scale (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (tot : IntrinsicSum Q k k t)
    (nx : am_mul Q e o n ξ ι) (ik : am_mul Q e o ι k μ)
    (rx : Aligned Q e ξ) (rk : Aligned Q e k)
    (gt : am_mul Q e o g t r) (mg : am_mul Q e o μ g z) : am_mul Q e o ξ r z := by
  have sum := ad_right w (an_group w) two am_one_left am_one_left nx
  obtain ⟨_,xk,_⟩ := am_total w rx k
  obtain ⟨_,xt,_⟩ := am_total w rx t
  have eq := (an_group w).single (ag_distrib w tot xk xk xt) (ad_right w (an_group w) sum xk xk ik)
  have xt' := am_move w xt am_refl am_refl eq
  have tg := aq_comm w gt (an_sum_axis w rk rk tot)
  obtain ⟨_,xr,_⟩ := am_total w rx r
  exact am_move w xr am_refl am_refl (am_rev (am_assoc w xt' tg mg xr))

theorem signed_ten (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (two : IntrinsicSum Q e e n) (pn : ro_positive Q e o n) (pm : ro_positive Q e o m)
    (nm : am_mul Q e o n m k) (uv : am_mul Q e o u v n) (xy : am_mul Q e o x y m)
    (up : am_star Q e o u p) (xl : am_star Q e o x l)
    (xv : am_mul Q e o x v a) (xu : am_mul Q e o x u c)
    (ak : am_mul Q e o a b k) (ck : am_mul Q e o c d k)
    (energy : EnergyBisector Q e o h n m v p y l) : SignedTen Q e o f h k v p y l x a b c d := by
  obtain ⟨i,j,η,γ,g,b,t,r,vv,yy,ih,jg,hg,nm',tot,_,bis,gt,_⟩ := energy
  have bk := am_congr w nm' nm am_refl am_refl
  have sum := (ag_rows w bk bk am_refl).mp tot
  have rn := ad_axis w nm
  have rk := am_closed w nm (am_closed w xy (hs_args w yy).1)
  obtain ⟨ξ,xx⟩ := scalar_norm w (ad_axis w xy)
  obtain ⟨τ,aa⟩ := scalar_norm w (am_closed w xv (hs_args w vv).1)
  obtain ⟨σ,cc⟩ := scalar_norm w (am_closed w xu (ad_axis w uv))
  have rx := (norm_pair_axis w xx).1
  have px : ro_positive Q e o ξ :=
    ⟨ro_diag w (norm_pair_axis w xx),fun z => pm.2 ((am_zero w xy).mpr (.inl ((norm_zero w xx).mp z)))⟩
  obtain ⟨ι,nx,_⟩ := am_total w rn ξ
  have ri := am_closed w nx rx
  obtain ⟨ψ,ii,_⟩ := am_total w ri ι
  obtain ⟨ω,kk,_⟩ := am_total w rk k
  obtain ⟨μ,ik,_⟩ := am_total w ri k
  have rm := am_closed w ik rk
  obtain ⟨θ,ih',_⟩ := am_total w ri η
  obtain ⟨φ,mj,_⟩ := am_total w rm γ
  obtain ⟨q,mh,_⟩ := am_total w rm η
  obtain ⟨z,mg,_⟩ := am_total w rm g
  have plus := ag_distrib w hg mh mg mj
  obtain ⟨_,kt,_⟩ := am_total w rk θ
  have kq := am_move w kt am_refl am_refl (am_rev (am_assoc w (aq_comm w ik rk) ih' mh kt))
  obtain ⟨ts,add⟩ := norm_products w pn uv up vv ih xx xv xu aa cc nx ii ih'
  have big := norm_square_sum w pm xy xl yy jg xx nm nx ii kk ik mj
  have group := an_group w
  obtain ⟨α,ka⟩ := group.reversible.onto k τ
  obtain ⟨β,kb⟩ := group.reversible.onto k σ
  obtain ⟨_,ab,_⟩ := am_total w (az_diff_axis w rk (norm_pair_axis w aa).1 ka) β
  have eq := group.cancel (norm_difference w ka kb ts kk add kq big ab) plus am_refl
  exact ⟨ξ,τ,σ,α,β,r,z,xx,px,aa,cc,ka,kb,bis,am_move w ab am_refl am_refl eq,
    twice_scale w two sum nx ik rx rk gt mg,fun sign =>
      ⟨norm_hit w pin sign (aq_live w nm pn.2 pm.2) ak aa ka,
       norm_hit w pin sign (aq_live w nm pn.2 pm.2) ck cc kb⟩⟩

#print axioms norm_hit
#print axioms SignedTen
#print axioms twice_scale
#print axioms signed_ten
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
