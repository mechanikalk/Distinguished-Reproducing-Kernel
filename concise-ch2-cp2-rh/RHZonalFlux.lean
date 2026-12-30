import RHZonalSequence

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- The coefficient of -D[X²(1-X)DF] at X^(j+1) equals that of
    l X F. Here c and m are the adjacent derivative readings. This
    graph contains no product of two counts and no spectral formula. -/
def ZFlux (Q : X → X → Prop) (e o l j k a b : X) :=
  ∃ r c m h v, IntrinsicSum Q j e k ∧ IntrinsicSum Q k e r ∧
    am_mul Q e o k b c ∧ am_mul Q e o j a m ∧ IntrinsicSum Q c h m ∧
    am_mul Q e o r h v ∧ am_mul Q e o l a v

theorem zflux_iff (w : rw_marked Q e o f M D P) (hj : rc_count Q e o j)
    (rl : Aligned Q e l) : ZFlux Q e o l j k a b ↔ ZStep Q e o l j k a b := by
  have group := an_group w
  have rj := am_star_axis w (rc_self w hj)
  constructor
  · rintro ⟨r,c,m,h,v,jk,kr,kb,ja,ch,rh,la⟩
    have rk := ad_axis w kb
    have rr := ad_axis w rh
    obtain ⟨t,jr,_⟩ := am_total w rj r
    obtain ⟨q,lq⟩ := group.reversible.onto l t
    obtain ⟨u,qa,_⟩ := am_total w (az_diff_axis w rl (am_closed w jr rr) lq) a
    obtain ⟨d,prod,_⟩ := am_total w rk r
    obtain ⟨x,rc,_⟩ := am_total w rr c
    obtain ⟨y,rm,_⟩ := am_total w rr m
    have vx := an_swap w (ag_distrib w ch rc rh rm)
    have vu := ad_right w group lq la qa (am_compose w (aq_comm w jr rr) ja rm)
    have xu := group.cancel vx vu am_refl
    exact ⟨r,t,q,u,d,jk,kr,jr,lq,qa,prod,
      am_compose w (aq_comm w prod rr) kb (am_move w rc am_refl am_refl xu)⟩
  rintro ⟨r,t,q,u,d,jk,kr,jr,lq,qa,prod,db⟩
  have rr := am_star_axis w (rc_self w (rc_succ (rc_succ hj jk) kr))
  obtain ⟨c,kb,_⟩ := am_total w (ad_axis w prod) b
  obtain ⟨m,ja,_⟩ := am_total w rj a
  obtain ⟨h,ch⟩ := group.reversible.onto c m
  obtain ⟨x,rc,_⟩ := am_total w rr c
  obtain ⟨y,rm,_⟩ := am_total w rr m
  obtain ⟨v,rh,_⟩ := am_total w rr h
  obtain ⟨p,la,_⟩ := am_total w rl a
  have ux := am_assoc w (aq_comm w prod rr) kb db rc
  have up := an_swap w (ad_right w group lq la qa (am_compose w (aq_comm w jr rr) ja rm))
  have xp := (ag_rows w ux am_refl am_refl).mp up
  have pv := group.cancel xp (ag_distrib w ch rc rh rm) am_refl
  exact ⟨r,c,m,h,v,jk,kr,kb,ja,ch,rh,am_move w la am_refl am_refl pv⟩

/-- Every count has a reading, the origin reproduces the two tables and the
    divergence equation holds for every pair of adjacent readings.
    No uniqueness, recurrence, rationality or termination is stipulated. -/
def ZResponse (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (l : X) (A : X → X → Prop) :=
  (∀ a, A o a ↔ K o o a ∧ L o o a) ∧ (∀ j a, A j a → rc_count Q e o j ∧ Aligned Q e a) ∧
  (∀ j, rc_count Q e o j → ∃ a, A j a) ∧
  ∀ j k a b, A j a → A k b → IntrinsicSum Q j e k → ZFlux Q e o l j k a b

theorem zonal_unit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (K o o a ↔ a = e) ∧ (L o o a ↔ a = e) := by
  have both := ac_unit w (ap_zero w o)
  have ke := (k' _ _ _).mpr both.1
  have le := (l' _ _ _).mpr both.2
  exact ⟨⟨fun ka => pin (rw_exact pin am_unit) ((compact_entries w k').2.1 _ _ _ _ ka ke),
      fun eq => eq.symm ▸ ke⟩,
    ⟨fun la => pin (rw_exact pin am_unit) ((partner_entries w l').2.1 _ _ _ _ la le),
      fun eq => eq.symm ▸ le⟩⟩

theorem zcoeff_response (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rl : Aligned Q e l) : ZResponse Q e o K L l (ZCoeff Q e o l) := by
  refine ⟨?_,fun _ _ p => ⟨zcoeff_count p,zcoeff_axis p⟩,
    fun _ => zcoeff_total w pin rl,?_⟩
  · intro a
    have both := zonal_unit (a:=a) w pin k' l'
    constructor
    · intro path
      have eq := zcoeff_single w pin path zcoeff_first
      exact ⟨both.1.mpr eq,both.2.mpr eq⟩
    intro ka
    have eq := both.1.mp ka.1
    subst a
    exact zcoeff_first
  intro j k a b left right jk
  have hj := zcoeff_count left
  obtain ⟨c,rc,step⟩ := zstep_total w rl hj (zcoeff_axis left) jk
  have eq := zcoeff_single w pin right (zcoeff_next hj rc left step)
  subst b
  exact (zflux_iff w hj rl).mpr step

#print axioms ZFlux
#print axioms zflux_iff
#print axioms ZResponse
#print axioms zonal_unit
#print axioms zcoeff_response
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
