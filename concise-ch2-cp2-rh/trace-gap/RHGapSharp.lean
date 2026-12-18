import RHGapLimit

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
variable {A B C E F G H I J U V W Y Z : X}

/-- Each recovered prime has an off-line equality case. Take z=1+n
    and a real square root d. Then x=d+d*=2d, t=2z=d x, so
    N(t)=(1+n) x². No larger uniform coefficient works even for a
    single reading of that prime. -/
theorem gap_sharp (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) :
    ∃ s a d c z x r t h, IntrinsicSum Q e n z ∧
      IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧ am_star Q e o d d ∧ am_mul Q e o d d z ∧
      Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ ¬ Critical Q e o s ∧
      IntrinsicSum Q d d x ∧ am_mul Q e o x x r ∧ ro_positive Q e o r ∧
      IntrinsicSum Q z z t ∧ PathTrace Q e o S K L z p t ∧ NormAt Q e o t h ∧
      am_mul Q e o z r h := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨z,en⟩ := total e n
  have pz := ro_rise w (ro_diag w (norm_pair_axis w pn)) (ro_unit w) (an_swap w en)
  obtain ⟨d,sd,dd⟩ := pz.1
  have rd := ad_axis w dd
  have rz := am_closed w dd rd
  obtain ⟨u,ru,ed,_⟩ := ah_sum w am_unit rd
  obtain ⟨_,ee⟩ := total e e
  obtain ⟨s,ts⟩ := solve_scale w (ro_rise w (ro_unit w).1 (ro_unit w) ee) u
  have rs := divide_axis w (ro_rise w (ro_unit w).1 (ro_unit w) ee) ts ru
  obtain ⟨a,sa⟩ := group.reversible.onto s e
  have ad := an_swap w (az_difference w ed ((ri_double w ee).mp ts) sa)
  obtain ⟨q,sq,_⟩ := am_total w rs a
  obtain ⟨i',neg,_⟩ := group.inverse q
  obtain ⟨j,twice⟩ := total i' i'
  obtain ⟨c,four⟩ := total j j
  obtain ⟨_,shift⟩ := total c e
  have same := am_congr w (shift_square w sa sq neg twice four shift ad) dd am_refl am_refl
  have cz := (ag_rows w am_refl am_refl same).mp shift
  obtain ⟨x,dx⟩ := total d d
  have sx := ap_star_add w sd sd dx dx
  have live : ¬ SameRow Q x o := fun xo =>
    pz.2 ((am_zero w dd).mpr (.inl (ri_half_unique w dx (zero o).1 xo)))
  obtain ⟨r,xx,_⟩ := am_total w (am_star_axis w sx) x
  have pr : ro_positive Q e o r := ⟨⟨x,sx,xx⟩,fun h => ((am_zero w xx).mp h).elim live live⟩
  obtain ⟨t,dt,_⟩ := am_total w rd x
  have zz := ag_distrib w dx dd dd dt
  obtain ⟨h,nh⟩ := scalar_norm w (an_sum_axis w rz rz zz)
  have edge := residual_prime_edge w hi eq k' l' hp (unit_one w hi).1 (am_one_live w)
    (am_one_right w (gaussian_axis w hp.1)) pn
  obtain ⟨k,ez⟩ := total e z
  have rn := norm_aligned w pn
  have one : NormStep Q e o z n e e t k :=
    ⟨z,n,am_one_right w rz,ez,am_one_right w rn,az_rotate w (an_swap w en) ez zz⟩
  have start : Columns Q e o S K L z e e e o e := fun _ init _ => init
  have path : PathTrace Q e o S K L z p t :=
    ⟨t,k,e,e,columns_step start edge one (second_start w rz rn),o,(zero e).1,(zero t).2⟩
  exact ⟨s,a,d,c,z,x,r,t,h,en,sa,ad,sd,dd,⟨a,q,i',j,sa,sq,neg,twice,four⟩,cz,
    fun on => live ((residual_line w rs sa ad sd dx).mpr on),dx,xx,pr,zz,path,nh,
    norm_mul w ⟨d,sd,dd⟩ ⟨x,sx,xx⟩ dt nh⟩

#print axioms gap_sharp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
