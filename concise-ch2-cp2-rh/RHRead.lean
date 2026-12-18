import RHBall
import RHMixed
import RHPrimeStar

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

variable {K L : X → X → X → Prop}

/-- Common readings give the pairing on the ball. The separation
    hypothesis here is exactly the one recovered on the scalar axis. -/
theorem ball_read (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : rball Q e o x) (hy : rball Q e o y) (kx : K x y k) (lx : L x y l) :
    ∃ a, ap_value Q e o x y a ∧ ∀ u v b, rball Q e o u → rball Q e o v →
      K u v k → L u v l → ap_value Q e o u v b → b = a := by
  obtain ⟨a,xy,_⟩ := ap_total w x y
  refine ⟨a,xy,?_⟩
  intro u v b hu hv ku lu uv
  exact pin (rw_exact pin xy.1)
    (ball_match w k' l' hu hv hx hy uv xy ⟨⟨k,ku,kx⟩,l,lu,lx⟩)

/-- Three cannot be a lattice unit. Its norm would give a factorization
    of one by two copies of three in the recovered counts. -/
theorem three_nonunit (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) :
    ¬ LatticeUnit Q e o i n := by
  intro unit
  have ht := rc_succ (count_one w) two
  have hn := rc_succ ht three
  obtain ⟨b,nb,prod⟩ := unit_norm w hi unit
  have bn := am_star_congr w nb (rc_self w hn) am_refl
  have ne := (factor_one w hn hn (am_move w prod am_refl bn am_refl)).1
  exact roc_live w (count_one w) two
    (rc_injective w three ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ne)

/-- At the reciprocal of a lattice point the competing solution cannot
    occur even if the other comparison is completely unrestricted. -/
theorem reciprocal_match (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hd : Gaussian Q e o i d) (da : am_mul Q e o d a e)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b)
    (hit : hs_match K L x y u v) : SameRow Q a b := by
  have g := (an_group w).reversible.toProbeSum
  obtain ⟨t,two⟩ := g.total e e
  obtain ⟨n,three⟩ := g.total t e
  rcases hs_match_ambiguity w two three xy uv (hs_match_tables k' l' hit) with eq|⟨neg,ab⟩
  · exact eq
  obtain ⟨r,dn,_⟩ := am_total w (ad_axis w da) n
  have rb := am_congr w (am_compose w da ab dn) am_one_left am_refl am_refl
  have gn := gaussian_real w hi (.inl (rc_succ (rc_succ (count_one w) two) three))
  have gb := gaussian_mul w hi hd gn (am_move w dn am_refl am_refl rb)
  have ua : LatticeUnit Q e o i a :=
    ⟨gaussian_neg w gb (an_swap w neg),d,hd,am_reverse w da⟩
  exact (three_nonunit w hi two three (unit_product w hi ua (unit_neg w ua neg) ab)).elim

/-- The two mixed readings determine the Gaussian mixed denominator
    itself, without a root convention or a bound on the second pair. -/
theorem mixed_read (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hq : Gaussian Q e o i q) (hs : Gaussian Q e o i s)
    (qx : am_mul Q e o q x e) (sy : am_mul Q e o s y e)
    (sb : am_star Q e o s b) (qb : am_mul Q e o q b d)
    (kx : K x y k) (lx : L x y l) :
    ∀ r, (∃ u v a, K u v k ∧ L u v l ∧ ap_value Q e o u v a ∧ am_mul Q e o r a e) ↔ r = d := by
  obtain ⟨a,xy,_⟩ := ap_total w x y
  have da := inverse_mixed w qx sy sb qb xy
  have gd := gaussian_mul w hi hq (gaussian_star w hi hs sb) qb
  intro r
  constructor
  · rintro ⟨u,v,c,ku,lu,uv,rc⟩
    have ac := reciprocal_match w hi k' l' gd da xy uv ⟨⟨k,kx,ku⟩,l,lx,lu⟩
    have ra := am_move w rc am_refl (am_rev ac) am_refl
    have na := fun h => am_one_live w ((am_zero w da).mpr (.inr h))
    exact pin (rw_exact pin (ad_axis w da))
      ((am_cancel w na (am_reverse w ra) (am_reverse w da)).mpr am_refl)
  rintro rfl
  exact ⟨x,y,a,kx,lx,xy,da⟩

/-- Use a diagonal and two off-diagonal entries. The names of the
    points giving those entries are existential, with no lattice,
    factor, adjoint, or primality test in the definition. -/
def CellRatio (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (c k l t : X) : Prop :=
  ∃ z u v h a, K z z c ∧ K u v k ∧ L u v l ∧
    ap_value Q e o z z h ∧ ap_value Q e o u v a ∧ am_mul Q e o a t h

theorem mixed_ratio (w : rw_marked Q e o f M D P)
    (qx : am_mul Q e o q x e) (sy : am_mul Q e o s y e)
    (pq : am_mul Q e o p q s) (pt : am_star Q e o p t)
    (xx : ap_value Q e o x x c) (xy : ap_value Q e o x y a) : am_mul Q e o a t c := by
  obtain ⟨u,_,qu,_⟩ := am_star_total w (ad_axis w qx)
  obtain ⟨n,qn,_⟩ := am_total w (ad_axis w qx) u
  obtain ⟨b,_,sb,_⟩ := am_star_total w (ad_axis w sy)
  obtain ⟨d,qb,_⟩ := am_total w (ad_axis w qx) b
  have nc := inverse_mixed w qx qx qu qn xx
  have da := inverse_mixed w qx sy sb qb xy
  have nt := step_mixed w ⟨u,qu,qn⟩ pq pt sb qb
  have nn := fun h => am_one_live w ((am_zero w nc).mpr (.inl h))
  obtain ⟨v,ta,_⟩ := am_total w (am_star_axis w (am_star_rev w pt)) a
  obtain ⟨_,nv,_⟩ := am_total w (ad_axis w nc) v
  have vc := (am_cancel w nn nv nc).mpr (am_rev (am_assoc w nt ta da nv))
  exact am_move w (aq_comm w ta xy.1) am_refl am_refl vc

theorem mixed_inverse (w : rw_marked Q e o f M D P)
    (qx : am_mul Q e o q x e) (sy : am_mul Q e o s y e)
    (pq : am_mul Q e o p q s) (pr : am_mul Q e o p r e)
    (yy : ap_value Q e o y y c) (xy : ap_value Q e o x y a) : am_mul Q e o a r c := by
  have rp := am_reverse w pr
  have rs := am_total w (ad_axis w rp) s
  obtain ⟨_,mul,_⟩ := rs
  have sr := aq_comm w (am_move w mul am_refl am_refl
    (am_congr w (am_compose w rp pq mul) am_one_left am_refl am_refl)) (ad_axis w sy)
  obtain ⟨u,rx,_⟩ := am_total w (ad_axis w rp) x
  obtain ⟨_,su,_⟩ := am_total w (ad_axis w sy) u
  have ns := fun h => am_one_live w ((am_zero w sy).mpr (.inl h))
  have uy := (am_cancel w ns su sy).mpr (am_rev (am_assoc w sr rx qx su))
  obtain ⟨_,ra,_⟩ := am_total w (ad_axis w rp) a
  have read := ap_linear w xy (am_move w rx am_refl am_refl uy) ra
  exact am_move w (aq_comm w ra xy.1) am_refl am_refl (ap_unique w read yy)

/-- The same mixed outputs can be compared against either diagonal.
    Any presentation of those three outputs gives the same ratio. -/
theorem cell_ratio_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hq : Gaussian Q e o i q) (hs : Gaussian Q e o i s)
    (qx : am_mul Q e o q x e) (sy : am_mul Q e o s y e)
    (cz : K z z c) (kx : K x y k) (lx : L x y l)
    (zz : ap_value Q e o z z m) (xy : ap_value Q e o x y a)
    (rt : Aligned Q e t) (at' : am_mul Q e o a t m) :
    ∀ r, CellRatio Q e o K L c k l r ↔ r = t := by
  obtain ⟨b,_,sb,_⟩ := am_star_total w (ad_axis w sy)
  obtain ⟨d,qb,_⟩ := am_total w (ad_axis w qx) b
  have da := inverse_mixed w qx sy sb qb xy
  have gd := gaussian_mul w hi hq (gaussian_star w hi hs sb) qb
  intro r
  constructor
  · rintro ⟨z',u,v,g,j,cu,ku,lu,uu,uv,jr⟩
    have aj := reciprocal_match w hi k' l' gd da xy uv ⟨⟨k,kx,ku⟩,l,lx,lu⟩
    have gh := ap_unique w uu (hs_single_diagonal w (.inl k') ⟨c,cz,cu⟩ zz)
    have ar := am_move w jr (am_rev aj) am_refl gh
    have na := fun h => am_one_live w ((am_zero w da).mpr (.inr h))
    exact pin (rw_exact pin rt) ((am_cancel w na ar at').mpr am_refl)
  rintro rfl
  exact ⟨z,x,y,m,a,cz,kx,lx,zz,xy,at'⟩

theorem two_ratios (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hq : Gaussian Q e o i q) (hs : Gaussian Q e o i s)
    (qx : am_mul Q e o q x e) (sy : am_mul Q e o s y e)
    (pq : am_mul Q e o p q s) (pt : am_star Q e o p t) (pr : am_mul Q e o p r e)
    (cx : K x x c) (dy : K y y d) (kx : K x y k) (lx : L x y l) :
    (∀ u, CellRatio Q e o K L c k l u ↔ u = t) ∧
    (∀ u, CellRatio Q e o K L d k l u ↔ u = r) := by
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨_,yy,_⟩ := ap_total w y y
  obtain ⟨_,xy,_⟩ := ap_total w x y
  exact ⟨cell_ratio_iff w pin hi k' l' hq hs qx sy cx kx lx xx xy
      (am_star_axis w (am_star_rev w pt)) (mixed_ratio w qx sy pq pt xx xy),
    cell_ratio_iff w pin hi k' l' hq hs qx sy dy kx lx yy xy
      (ad_axis w (am_reverse w pr)) (mixed_inverse w qx sy pq pr yy xy)⟩

#print axioms ball_read
#print axioms three_nonunit
#print axioms reciprocal_match
#print axioms mixed_read
#print axioms mixed_ratio
#print axioms mixed_inverse
#print axioms cell_ratio_iff
#print axioms two_ratios
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
