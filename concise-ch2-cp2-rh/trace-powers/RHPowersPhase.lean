import RHPowersLift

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

/-- A phase v whose kth power is a quarter turn, with the error
    to u recorded as k N(u−v)+h=2. The nonnegative h is the slack. -/
def DyadicPhase (Q : X → X → Prop) (e o t k u : X) : Prop :=
  ∃ v T d A y h, NormAt Q e o v e ∧ Turn Q e o T ∧ rpow_at Q e o v k T ∧
    IntrinsicSum Q v d u ∧ NormAt Q e o d A ∧ am_mul Q e o k A y ∧
    ro_real_square Q e o h ∧ IntrinsicSum Q y h t

theorem powers_lift (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e t) (kk : IntrinsicSum Q k k l)
    (nu : NormAt Q e o u e) (uu : am_mul Q e o u u U) (old : DyadicPhase Q e o t k U) :
    DyadicPhase Q e o t l u := by
  obtain ⟨V,T,x,n,m,h,nv,turn,vk,vx,xn,kn,ph,mh⟩ := old
  obtain ⟨v,vn,vv⟩ := powers_unit_root w nv
  obtain ⟨η,d,g,A,B,r,ηη,nη,ηd,ug,da,gb,pr,_,tr⟩ := powers_sign w ee nu vn vv
  have ab := norm_mul w da gb (powers_difference w uu ηη ηd ug vx) xn
  obtain ⟨y,b,la,pb,yb⟩ := powers_budget w ee kk (rpow_count vk)
    (ro_diag w (norm_pair_axis w da)) pr tr ab kn ph mh
  obtain ⟨_,_,p,_⟩ := rpow_total w (ad_axis w ηη) (rpow_count vk)
  have pt := rpow_add w p p kk ((rpow_product w ηη p p).mp vk)
  exact ⟨η,T,d,A,y,b,nη,turn,pt,ηd,da,la,pb,yb⟩

/-- For every recovered depth j, construct the count k=2^j.
    A single k works for every target phase. -/
theorem powers_phases (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ee : IntrinsicSum Q e e t) (cj : rc_count Q e o j) :
    ∃ k, rc_count Q e o k ∧ rpow_at Q e o t j k ∧
      ∀ u, NormAt Q e o u e → DyadicPhase Q e o t k u := by
  have rt := an_sum_axis w am_unit am_unit ee
  refine rc_induct cj (fun l => ∃ k, rc_count Q e o k ∧ rpow_at Q e o t l k ∧
    ∀ u, NormAt Q e o u e → DyadicPhase Q e o t k u) ?_ ?_
  · intro l lo
    refine ⟨e,count_one w,rpow_null rt lo am_refl,?_⟩
    intro u nu
    obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w hi)
    have ni : NormAt Q e o i e := ⟨j,ij,(turn_star w hi ij).2⟩
    obtain ⟨N,en,ii⟩ := hi
    obtain ⟨η,d,g,A,B,r,ηη,nη,ηd,_,da,_,pr,ar,_⟩ := powers_sign w ee nu ni ii
    exact ⟨η,η,d,A,A,r,nη,⟨N,en,ηη⟩,rpow_one w (ad_axis w ηη),ηd,da,am_one_left,pr,ar⟩
  rintro l m _ ⟨k,ck,pk,all⟩ lm
  obtain ⟨K',kk⟩ := (an_group w).reversible.toProbeSum.total k k
  refine ⟨K',count_add w ck ck kk,rpow_succ pk lm ((ri_double w ee).mpr kk),?_⟩
  intro u nu
  obtain ⟨_,su,_⟩ := id nu
  obtain ⟨U,uu,_⟩ := am_total w (am_star_axis w su) u
  have ru := ad_axis w uu
  obtain ⟨_,nU⟩ := scalar_norm w (am_closed w uu ru)
  have eq := am_congr w (norm_mul w nu nu uu nU) am_one_left am_refl am_refl
  obtain ⟨y,sy,uy⟩ := nU
  exact powers_lift w ee kk nu uu (all U ⟨y,sy,am_move w uy am_refl am_refl eq⟩)

#print axioms DyadicPhase
#print axioms powers_lift
#print axioms powers_phases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
