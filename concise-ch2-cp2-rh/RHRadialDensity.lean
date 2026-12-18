import RHWeightTower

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem radial_normalization (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (ka : K x x a) (pa : ro_positive Q e o a) (xo : K x o e) (oo : K o o e) :
    ∃ u n, Amplitude Q e o K x o u ∧ NormAt Q e o u n ∧ am_mul Q e o a n e := by
  obtain ⟨p,hp⟩ := diagonal_root (U:=K) w pin ⟨a,ka,pa⟩
  obtain ⟨rp,np⟩ := diagonal_live w hp
  obtain ⟨u,ru,_,_,pu,up,_⟩ := am_inverse w rp np
  obtain ⟨n,un⟩ := scalar_norm w ru
  refine ⟨u,n,⟨p,e,p,e,hp,⟨e,oo,ro_unit w,am_one_left⟩,am_one_right w rp,xo,up⟩,un,?_⟩
  obtain ⟨d,kd,pp,sq⟩ := hp
  have pn : NormAt Q e o p a :=
    ⟨p,ro_self w pp.1,am_move w sq am_refl am_refl (single x x _ _ kd ka)⟩
  exact norm_mul w pn un pu ⟨e,am_star_one,am_one_left⟩

/-- In the ball the partner table reads the forward determinant directly. -/
theorem partner_density (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (bx : rball Q e o x) :
    L x x a ↔ PlaneDet Q e o f (FirstResponse Q e o false x x) a := by
  have faces := (determinant_faces (K:=ac_compact Q e o) w (fun _ _ _ => Iff.rfl) l' x x a).2
  refine faces.trans (Iff.trans ?_ (response_det w).symm)
  constructor
  · rintro (g|zero)
    · exact g
    exact False.elim (((hs_ball w zero.1).mp bx).2 am_refl)
  exact Or.inl

/-- The compact density is the squared normalized amplitude to the origin.
    On the ball the partner density is its own table's reciprocal squared
    amplitude. All normalizations use the same frame. -/
theorem radial_density (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x : X) :
    (∃ u m a, K x x a ∧ Amplitude Q e o K x o u ∧ NormAt Q e o u m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧ am_mul Q e o a m e) ∧
    (rball Q e o x → ∃ v n b, L x x b ∧ Amplitude Q e o L x o v ∧ NormAt Q e o v n ∧
      PlaneDet Q e o f (FirstResponse Q e o false x x) b ∧ am_mul Q e o b n e) := by
  have xo := ac_unit w (ap_null w (ra_origin w) x)
  have oo := ac_unit w (ap_zero w o)
  obtain ⟨_,single,diagonal⟩ := compact_entries w k'
  obtain ⟨a,ka,pa⟩ := diagonal x
  obtain ⟨u,m,hu,um,am⟩ := radial_normalization w pin single ka pa
    ((k' _ _ _).mpr xo.1) ((k' _ _ _).mpr oo.1)
  have back := (determinant_faces w k' l' x x a).1.mp ka
  refine ⟨⟨u,m,a,ka,hu,um,(response_det w).mpr ((metric_inverse_area w back).mpr am),am⟩,?_⟩
  intro bx
  obtain ⟨_,second,positive⟩ := partner_entries w l'
  obtain ⟨b,lb,pb⟩ := positive x bx
  obtain ⟨v,n,hv,vn,bn⟩ := radial_normalization w pin second lb pb
    ((l' _ _ _).mpr xo.2) ((l' _ _ _).mpr oo.2)
  exact ⟨v,n,b,lb,hv,vn,(partner_density w l' bx).mp lb,bn⟩

#print axioms radial_normalization
#print axioms partner_density
#print axioms radial_density
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
