import RHRadiusCritical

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

variable {α β γ μ ω : X}

/-- Different names for the positive root of two give the same radius. -/
theorem radius_unique (w : rw_marked Q e o f M D P) (one : RadiusScale Q e o a b c m)
    (two : RadiusScale Q e o α β γ μ) :
    SameRow Q b β ∧ SameRow Q a α ∧ SameRow Q c γ := by
  obtain ⟨ee,ea,bb,aa,_,pb,_⟩ := one
  obtain ⟨ee',ea',bb',aa',_,pb',_⟩ := two
  have group := an_group w
  have eq := (rr_square_split w (am_move w bb am_refl am_refl (group.single ee ee')) bb').resolve_right
    (fun h => pb.2 (ro_proper w pb.1 pb'.1 h).1)
  have eq' := group.cancel ea ea' eq
  exact ⟨eq,eq',am_congr w aa aa' eq' eq'⟩

/-- The finite bound stated as an exact sum, without division or
    a tolerance. The remainder is a recovered nonnegative square. -/
theorem radius_inequality (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ) (dd : am_mul Q e o d d z)
    (dn : NormAt Q e o d n) (path : PathTrace Q e o S K L z x t)
    (nl : NormAt Q e o x l) (el : IntrinsicSum Q e l k) (tt : NormAt Q e o t h) :
    ∃ A B C R, am_mul Q e o k γ A ∧ am_mul Q e o k n B ∧ IntrinsicSum Q B h C ∧
      ro_real_square Q e o R ∧ IntrinsicSum Q A R C := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have pk := ro_add w (ro_unit w).1 (ro_diag w (norm_pair_axis w nl)) el
  have ph := ro_diag w (norm_pair_axis w tt)
  have rk := am_star_axis w (ro_self w pk)
  obtain ⟨A,kg,_⟩ := am_total w rk γ
  obtain ⟨B,kn,_⟩ := am_total w rk n
  obtain ⟨C,bh⟩ := total B h
  obtain ⟨j,gj⟩ := group.reversible.onto γ n
  have pn := ro_diag w (norm_pair_axis w dn)
  have pc := scale.2.2.2.2.2.2
  have direct : ro_real_square Q e o j → ∃ R, ro_real_square Q e o R ∧ IntrinsicSum Q A R C := by
    intro pj
    obtain ⟨q,kj,_⟩ := am_total w rk j
    obtain ⟨R,qh⟩ := total q h
    exact ⟨R,ro_add w (ro_product w pk pj kj) ph qh,az_rotate w (ag_distrib w gj kg kj kn) qh bh⟩
  suffices done : ∃ R, ro_real_square Q e o R ∧ IntrinsicSum Q A R C by
    obtain ⟨R,pR,ar⟩ := done
    exact ⟨A,B,C,R,kg,kn,bh,pR,ar⟩
  rcases ro_trichotomy w (ro_difference w (ro_self w pc.1) (ro_self w pn) gj) with
    jo|pj|⟨y,py,jy⟩
  · exact direct (ro_transport w ro_zero (am_rev jo))
  · exact direct pj.1
  have ny := ro_back w gj jy
  obtain ⟨q,ky,_⟩ := am_total w rk y
  have low := radius_bound w hi eq k' l' scale dd dn path nl el tt py ny (zero γ).2 ro_zero ky
  obtain ⟨R,qr⟩ := group.reversible.onto q h
  have ar := defect_assoc w (ag_distrib w ny kn ky kg) qr bh
  have sr := ro_difference w (ro_self w (ro_product w pk py.1 ky)) (ro_self w ph) qr
  rcases ro_trichotomy w sr with ro|pr|⟨z,pz,rz⟩
  · exact ⟨R,ro_transport w ro_zero (am_rev ro),ar⟩
  · exact ⟨R,pr.1,ar⟩
  exact False.elim (low ⟨z,pz,ro_back w qr rz⟩)

#print axioms radius_unique
#print axioms radius_inequality
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
