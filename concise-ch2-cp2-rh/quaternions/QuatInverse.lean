import QuatNormProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i k u v x y z t : X}

theorem quat_scale_left (w : rw_marked Q e o f M D P)
    (p : QuatMul Q e o a b c d u v)
    (ka : am_mul Q e o k a x) (kb : am_mul Q e o k b y)
    (ku : am_mul Q e o k u z) (kv : am_mul Q e o k v t) :
    QuatMul Q e o x y c d z t := by
  obtain ⟨g,h,l,q,r,s,cg,dh,ac,bh,ad,bg,uq,rs⟩ := p
  have rk := ad_axis w ka
  obtain ⟨L,kl,_⟩ := am_total w rk l
  obtain ⟨B,kq,_⟩ := am_total w rk q
  obtain ⟨R,kr,_⟩ := am_total w rk r
  obtain ⟨S,ks,_⟩ := am_total w rk s
  exact ⟨g,h,L,B,R,S,cg,dh,am_compose w ka ac kl,am_compose w kb bh kq,
    am_compose w ka ad kr,am_compose w kb bg ks,
    ag_distrib w uq ku kq kl,ag_distrib w rs kr ks kv⟩

/-- Scaling the right input also scales the adjoints when the scalar
    is fixed. The same multiplier therefore appears in both coordinates. -/
theorem quat_scale_right (w : rw_marked Q e o f M D P)
    (p : QuatMul Q e o a b c d u v) (sk : am_star Q e o k k)
    (kc : am_mul Q e o k c x) (kd : am_mul Q e o k d y)
    (ku : am_mul Q e o k u z) (kv : am_mul Q e o k v t) :
    QuatMul Q e o a b x y z t := by
  obtain ⟨g,h,l,q,r,s,cg,dh,ac,bh,ad,bg,uq,rs⟩ := p
  have rk := am_star_axis w sk
  have ra := ad_axis w ac
  have rb := ad_axis w bh
  obtain ⟨G,kg,_⟩ := am_total w rk g
  obtain ⟨H,kh,_⟩ := am_total w rk h
  obtain ⟨L,kl,_⟩ := am_total w rk l
  obtain ⟨B,kq,_⟩ := am_total w rk q
  obtain ⟨R,kr,_⟩ := am_total w rk r
  obtain ⟨S,ks,_⟩ := am_total w rk s
  exact ⟨G,H,L,B,R,S,ac_star_product w sk cg kc kg,ac_star_product w sk dh kd kh,
    aq_comm w (am_compose w kc (aq_comm w ac (am_star_axis w cg)) kl) ra,
    aq_comm w (am_compose w kh (aq_comm w bh (am_star_axis w (am_star_rev w dh))) kq) rb,
    aq_comm w (am_compose w kd (aq_comm w ad (am_star_axis w dh)) kr) ra,
    aq_comm w (am_compose w kg (aq_comm w bg (am_star_axis w (am_star_rev w cg))) ks) rb,
    ag_distrib w uq ku kq kl,ag_distrib w rs kr ks kv⟩

/-- Scale both coefficients of the conjugate by the reciprocal norm.
    Its being fixed makes the resulting inverse work in both orders. -/
theorem quat_inverse (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (nz : ¬ (SameRow Q a o ∧ SameRow Q b o)) :
    ∃ c d, QuatMul Q e o a b c d e o ∧ QuatMul Q e o c d a b e o := by
  obtain ⟨n,p⟩ := quat_norm_total w ra rb
  have sn := quat_norm_fixed w p
  have nn : ¬ SameRow Q n o := fun no => nz ((quat_norm_zero w p).mp no)
  obtain ⟨k,rk,_,_,nk,kn,_⟩ := am_inverse w (am_star_axis w sn) nn
  obtain ⟨g,h,_,_,right,left⟩ := quat_conjugate w p
  obtain ⟨c,kg,_⟩ := am_total w rk g
  obtain ⟨d,kh,_⟩ := am_total w rk h
  exact ⟨c,d,quat_scale_right w right (ro_inv_fixed w sn nk rk) kg kh kn (am_zero_right w rk),
    quat_scale_left w left kg kh kn (am_zero_right w rk)⟩

/-- Two tests suffice. The perpendicular turn detects the adjoint of a.
    The scalar turn compares ib with its negative and forces b to vanish. -/
theorem quat_center_test (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (scalar : ∀ u v, QuatMul Q e o a b i o u v → QuatMul Q e o i o a b u v)
    (perp : ∀ u v, QuatMul Q e o a b o e u v → QuatMul Q e o o e a b u v) :
    am_star Q e o a a ∧ SameRow Q b o := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero law.origin
  obtain ⟨g,_,ag,_⟩ := am_star_total w ra
  obtain ⟨h,_,bh,_⟩ := am_star_total w rb
  constructor
  · obtain ⟨n,bn,_⟩ := law.inverse b
    obtain ⟨m,hm,_⟩ := law.inverse h
    have j := perp n a ⟨o,e,o,b,a,o,am_star_zero,am_star_one,am_zero_right w ra,
      am_one_right w rb,am_one_right w ra,am_zero_right w rb,an_swap w bn,(zero a).2⟩
    have r : QuatMul Q e o o e a b m g :=
      ⟨g,h,o,h,o,g,ag,bh,am_zero_left,am_one_left,am_zero_left,am_one_left,
        an_swap w hm,(zero g).1⟩
    exact am_star_move w ag am_refl (quat_mul_unique w r j).2
  have ri := turn_axis w hi
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  obtain ⟨p,ai,_⟩ := am_total w ra i
  obtain ⟨q,bj,_⟩ := am_total w rb j
  obtain ⟨r,ib,_⟩ := am_total w ri b
  have l := scalar p q ⟨j,o,p,o,o,q,ij,am_star_zero,ai,am_zero_right w rb,
    am_zero_right w ra,bj,(zero p).2,(zero q).1⟩
  have h' : QuatMul Q e o i o a b p r :=
    ⟨g,h,p,o,r,o,ag,bh,aq_comm w ai ri,am_zero_left,ib,am_zero_left,(zero p).2,(zero r).2⟩
  have qr := (quat_mul_unique w l h').2
  obtain ⟨opp,inv⟩ := turn_star w hi ij
  have rq := ag_distrib w opp (aq_comm w ib rb) bj (am_zero_right w rb)
  have ro := ri_half_unique w ((ag_rows w am_refl qr am_refl).mp rq) (zero o).1 am_refl
  exact ((am_zero w ib).mp ro).resolve_left
    (fun io => am_one_live w ((am_zero w inv).mpr (.inl io)))

theorem quat_center (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    (∀ c d u v, QuatMul Q e o a b c d u v → QuatMul Q e o c d a b u v) ↔
      am_star Q e o a a ∧ SameRow Q b o := by
  constructor
  · exact fun all => quat_center_test w hi ra rb (all i o) (all o e)
  rintro ⟨sa,bo⟩ c d u v ⟨g,h,p,q,r,s,cg,dh,ac,bh,ad,bg,uq,rs⟩
  have rc := am_star_axis w cg
  have rd := am_star_axis w dh
  have up := (rc_add_zero w ((am_zero w bh).mpr (.inl bo))).mp uq
  have rv := (rc_add_zero w ((am_zero w bg).mpr (.inl bo))).mp rs
  exact ⟨a,o,p,o,o,r,sa,.inl ⟨bo,am_refl⟩,aq_comm w ac rc,am_zero_right w rd,
    am_move w (am_zero_right w rc) am_refl (am_rev bo) am_refl,aq_comm w ad rd,
    (rc_add_zero w am_refl).mpr up,an_swap w ((rc_add_zero w am_refl).mpr rv)⟩

#print axioms quat_scale_left
#print axioms quat_scale_right
#print axioms quat_inverse
#print axioms quat_center_test
#print axioms quat_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
