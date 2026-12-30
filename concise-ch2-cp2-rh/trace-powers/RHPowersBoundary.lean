import RHPowersNet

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

/-- At z=−(√2−1)² the work cone is nonnegative. For a nonempty
    word the positive term 1+N(x) prevents even a row-zero trace. -/
theorem powers_exclude (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ) (zc : IntrinsicSum Q z γ o)
    (path : PathTrace Q e o S K L z x t) (null : SameRow Q t o) : False := by
  obtain ⟨u,h,v,g,col,diag⟩ := path
  have bz := am_zero_right w (ad_axis w scale.2.2.1)
  have bt := am_move w bz am_refl (am_rev null) am_refl
  rcases radius_pair w hi eq k' l' scale zc bz (am_null w) bt col diag with
    ⟨_,_,_,_,_,ee⟩|⟨l,k,b,m,p,a,c,_,pl,_,el,tv,_,zm,kp,ac,hc⟩
  · exact ri_two_live w ee null
  have bo := ap_unique w tv (ap_zero w v)
  have po := (am_zero w zm).mpr (.inl am_refl)
  have ka := (rc_add_zero w po).mp kp
  have pk := ro_rise w (ro_unit w).1 pl el
  obtain ⟨F,G,P',pf,_,zg,fp⟩ := hc
  have fc := (rc_add_zero w ((am_zero w zg).mpr (.inl am_refl))).mp fp
  have pb := ro_rise w (ro_transport w pf fc) pk
    (an_swap w ((ag_rows w (am_rev ka) am_refl am_refl).mp ac))
  exact pb.2 bo

/-- The norm-two endpoint has a repeated root √2. Every presentation
    of the shift excludes zero, even for paths using other primes. -/
theorem powers_edge (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ) :
    ∃ s a d c z j t, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      am_mul Q e o i α d ∧ NormAt Q e o d γ ∧ Casimir Q e o s c ∧
      IntrinsicSum Q c e z ∧ IntrinsicSum Q z γ o ∧ IntrinsicSum Q μ z j ∧
      IntrinsicSum Q j e t ∧ IntrinsicSum Q β β t ∧ PrimeBand Q e o μ s ∧
      Critical Q e o s ∧
      ∀ c' z' x h, Casimir Q e o s c' → IntrinsicSum Q c' e z' →
        PathTrace Q e o S K L z' x h → ¬ SameRow Q h o := by
  obtain ⟨_,ea,bb,aa,pa,pb,_⟩ := id scale
  obtain ⟨s,a,d,c,z,_,ia,sa,ad,cs,shift,mz,line⟩ := powers_point w hi pa aa
  have na : NormAt Q e o α γ := ⟨α,ro_self w pa.1,aa⟩
  obtain ⟨j,t,v,A,B,nz,je,ev,bu,bv,_,_,sum⟩ :=
    powers_band w pb bb (show NormAt Q e o e e from ⟨e,am_star_one,am_one_left⟩) ea na mz
  have one := am_one_right w (ad_axis w bb)
  have eqA := am_congr w bu one am_refl am_refl
  have eqB := am_congr w bv one am_refl (am_star_congr w ev am_star_one am_refl)
  have twice := (ag_rows w eqA eqB am_refl).mp sum
  have band : PrimeBand Q e o μ s := ⟨c,z,j,t,β,β,cs,shift,nz,je,ro_self w pb.1,bb,twice⟩
  obtain ⟨b,_,ib,_⟩ := am_star_total w (turn_axis w hi)
  have ni : NormAt Q e o i e := ⟨b,ib,(turn_star w hi ib).2⟩
  obtain ⟨m,u,du,prod⟩ := scalar_norm w (am_closed w ia (ad_axis w aa))
  have same := am_congr w (norm_mul w ni na ia (show NormAt Q e o d m from ⟨u,du,prod⟩))
    am_one_left am_refl am_refl
  refine ⟨s,a,d,c,z,j,t,sa,ad,ia,⟨u,du,am_move w prod am_refl am_refl same⟩,
    cs,shift,an_swap w mz,nz,je,twice,band,line,?_⟩
  rintro c' z' x h ⟨a',_,_,_,sa',prod',neg,twice',four⟩ shift' path
  have ad' := (ag_rows w ((an_group w).cancel sa sa' am_refl) am_refl am_refl).mp ad
  have dd := shift_square w sa' prod' neg twice' four shift' ad'
  obtain ⟨y,dy,my⟩ := (powers_imaginary w hi pa aa ia).1
  have zc := (ag_rows w (am_congr w dy dd am_refl am_refl) am_refl am_refl).mp (an_swap w my)
  exact powers_exclude w hi eq k' l' scale zc path

#print axioms powers_exclude
#print axioms powers_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
