import OddScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A signed quotient between counts always gives a count divisor. -/
theorem op_signed (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (hn : rc_count Q e o n) (hv : Whole Q e o v) (dv : am_mul Q e o d v n) :
    CountDvd Q e o d n := by
  rcases hv with h|⟨a,ha,av⟩
  · exact ⟨v,h,dv⟩
  obtain ⟨u,hu,da⟩ := cd_mul w hd ha
  exact cd_zero w hd (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hn)
    (ag_distrib w av da dv (am_zero_right w (cd_axis w hd)))).2

/-- Extract both coordinates of a count multiple. The trace determines
    the first row. Removing it and cancelling the turn gives the second. -/
theorem op_coordinates (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hd : rc_count Q e o d) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (iy : am_mul Q e o i y r) (xr : IntrinsicSum Q x r z)
    (dz : Divides Q e o i d z) : CountDvd Q e o d x ∧ CountDvd Q e o d y := by
  obtain ⟨v,⟨a,b,u,ha,hb,ib,au⟩,dv⟩ := dz
  have rd := cd_axis w hd
  have ri := turn_axis w hi
  obtain ⟨c,da,_⟩ := am_total w rd a
  obtain ⟨h,db,_⟩ := am_total w rd b
  obtain ⟨t,du,_⟩ := am_total w rd u
  obtain ⟨l,di,_⟩ := am_total w rd i
  have it := az_exchange w di (aq_comm w di ri) ib db du
  have ct := ag_distrib w au da du dv
  obtain ⟨s,_,zs,_,_⟩ := am_star_total w (an_sum_axis w (cd_axis w hx)
    (am_closed w iy (cd_axis w hy)) xr)
  obtain ⟨m,sum⟩ := (an_group w).reversible.toProbeSum.total z s
  have cc := gaussian_trace w hi (whole_mul w (.inl hd) ha da)
    (whole_mul w (.inl hd) hb db) it ct zs sum
  have xx := gaussian_trace w hi (.inl hx) (.inl hy) iy xr zs sum
  have cx := ri_half_unique w cc xx am_refl
  have tr' := (an_group w).cancel ((ag_rows w cx am_refl am_refl).mp ct) xr am_refl
  obtain ⟨j,_,ij,_,_⟩ := am_star_total w ri
  have ni : ¬ SameRow Q i o := fun h =>
    am_one_live w ((norm_zero w ⟨j,ij,(turn_star w hi ij).2⟩).mpr h)
  exact ⟨op_signed w hd hx ha (am_move w da am_refl am_refl cx),
    op_signed w hd hy hb (am_move w db am_refl am_refl ((am_cancel w ni it iy).mpr tr'))⟩

/-- If d divides y*z, it divides y times a common generator of d and z. -/
theorem op_pull (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (gen : CommonGenerator Q e o i d z g) (hy : Gaussian Q e o i y)
    (yz : am_mul Q e o y z a) (da : Divides Q e o i d a)
    (yg : am_mul Q e o y g b) : Divides Q e o i d b := by
  have ry := gaussian_axis w hy
  obtain ⟨c,yd,_⟩ := am_total w ry d
  obtain ⟨_,_,prod⟩ := id da
  obtain ⟨r,yr,u,hu,du⟩ := gen.2.2.2 _ (linear_pull w (multiples_linear w hi d) ry)
    ⟨c,yd,y,hy,aq_comm w yd (ad_axis w prod)⟩ ⟨a,yz,da⟩
  exact ⟨u,hu,am_move w du am_refl am_refl (am_congr w yr yg am_refl am_refl)⟩

/-- A divisor of x+i divides a real count precisely when its norm divides
    that count. The unit second coordinate reads the count back from d*(x+i). -/
theorem op_scalar (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xi : IntrinsicSum Q x i z)
    (hg : Gaussian Q e o i g) (gz : Divides Q e o i g z) (gn : NormAt Q e o g n)
    (hd : rc_count Q e o d) : Divides Q e o i g d ↔ CountDvd Q e o n d := by
  obtain ⟨t,gt,prod⟩ := id gn
  constructor
  · intro gd
    have hz : Gaussian Q e o i z :=
      ⟨x,e,i,.inl hx,.inl (count_one w),am_one_right w (turn_axis w hi),xi⟩
    obtain ⟨r,gr,hr⟩ := gaussian_norm w hi hg
    have hn := count_move w hr (norm_unique w gr gn)
    obtain ⟨u,hu,gu⟩ := gz
    obtain ⟨v,hv,tv⟩ := divides_star w hi gd gt (rc_self w hd)
    obtain ⟨q,uv,_⟩ := am_total w (gaussian_axis w hu) v
    obtain ⟨a,ha,dx⟩ := cd_mul w hd hx
    obtain ⟨c,di,_⟩ := am_total w (cd_axis w hd) i
    obtain ⟨s,dz,_⟩ := am_total w (cd_axis w hd) z
    have nq := aq_quad w gu tv prod uv (aq_comm w dz (gaussian_axis w hz))
    exact (op_coordinates w hi hn ha hd (aq_comm w di (turn_axis w hi))
      (ag_distrib w xi dx di dz) ⟨q,gaussian_mul w hi hu hv uv,nq⟩).2
  rintro ⟨k,hk,nk⟩
  exact divides_trans w hi ⟨t,gaussian_star w hi hg gt,prod⟩ ⟨k,gaussian_real w hi (.inl hk),nk⟩

/-- For z=x+i the common generator of d and z has norm d whenever
    d divides the norm of z. This works for every such generator. -/
theorem op_lift (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xi : IntrinsicSum Q x i z) (zb : NormAt Q e o z b)
    (hd : rc_count Q e o d) (gen : CommonGenerator Q e o i d z g)
    (db : CountDvd Q e o d b) : NormAt Q e o g d := by
  have hz : Gaussian Q e o i z :=
    ⟨x,e,i,.inl hx,.inl (count_one w),am_one_right w (turn_axis w hi),xi⟩
  obtain ⟨n,gn,hn⟩ := gaussian_norm w hi gen.1
  obtain ⟨t,gt,prod⟩ := id gn
  have ht := gaussian_star w hi gen.1 gt
  have dn : CountDvd Q e o d n := by
    obtain ⟨s,zs,zs'⟩ := zb
    obtain ⟨k,hk,dk⟩ := db
    have hs := gaussian_star w hi hz zs
    obtain ⟨u,sg,_⟩ := am_total w (gaussian_axis w hs) g
    have du := op_pull w hi gen hs (aq_comm w zs' (gaussian_axis w hs))
      ⟨k,gaussian_real w hi (.inl hk),dk⟩ sg
    obtain ⟨v,zt,_⟩ := am_total w (gaussian_axis w hz) t
    have dv := divides_star w hi du (rc_self w hd) (ac_star_product w (am_star_rev w zs) gt sg zt)
    have div := op_pull w hi gen ht (aq_comm w zt (gaussian_axis w ht)) dv
      (aq_comm w prod (gaussian_axis w ht))
    exact (op_coordinates w hi hd hn (rc_null am_refl) (am_zero_right w (turn_axis w hi))
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).2 div).1
  have nd := (op_scalar w hi hx xi gen.1 gen.2.2.1 gn hd).mp gen.2.1
  exact row_norm_transport w gn (cd_antisymm w nd dn)

/-- Taking a norm sends every divisor to a divisor. -/
theorem op_norm_dvd (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (gz : Divides Q e o i g z) (gn : NormAt Q e o g n) (zb : NormAt Q e o z b) :
    CountDvd Q e o n b := by
  obtain ⟨u,hu,gu⟩ := gz
  obtain ⟨k,uk,hk⟩ := gaussian_norm w hi hu
  exact ⟨k,hk,norm_mul w gn uk gu zb⟩

/-- On one unit column the norm also reflects divisibility. For the reverse
    implication compare both factors with a generator for the larger norm. -/
theorem op_reflect (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xi : IntrinsicSum Q x i z) (zb : NormAt Q e o z b)
    (nb : ¬ SameRow Q b o)
    (hp : Gaussian Q e o i p) (hq : Gaussian Q e o i q)
    (pz : Divides Q e o i p z) (qz : Divides Q e o i q z)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) :
    CountDvd Q e o n m ↔ Divides Q e o i p q := by
  refine ⟨?_,fun pq => op_norm_dvd w hi pq pn qm⟩
  intro nm
  have hz : Gaussian Q e o i z :=
    ⟨x,e,i,.inl hx,.inl (count_one w),am_one_right w (turn_axis w hi),xi⟩
  obtain ⟨s,qs,hs⟩ := gaussian_norm w hi hq
  have hm := count_move w hs (norm_unique w qs qm)
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi (gaussian_real w hi (.inl hm)) hz
  have gm := op_lift w hi hx xi zb hm gen (op_norm_dvd w hi qz qm zb)
  have pg : Divides Q e o i p g := by
    obtain ⟨t,pt,prod⟩ := pn
    obtain ⟨k,hk,nk⟩ := nm
    exact common_greatest w hi gen (divides_trans w hi
      ⟨t,gaussian_star w hi hp pt,prod⟩ ⟨k,gaussian_real w hi (.inl hk),nk⟩) pz
  have qg : Divides Q e o i q g := by
    obtain ⟨t,qt,prod⟩ := qm
    exact common_greatest w hi gen ⟨t,gaussian_star w hi hq qt,prod⟩ qz
  have nq : ¬ SameRow Q q o := by
    obtain ⟨_,_,prod⟩ := qz
    exact fun h => nb ((norm_zero w zb).mpr ((am_zero w prod).mpr (.inl h)))
  obtain ⟨u,hu,qu⟩ := qg
  obtain ⟨k,uk,_⟩ := gaussian_norm w hi hu
  have mk := norm_mul w qm uk qu gm
  have ke := (am_cancel w (fun h => nq ((norm_zero w qm).mp h)) mk
    (am_one_right w (cd_axis w hm))).mpr am_refl
  have unit := (unit_iff_norm w hi hu).mpr (row_norm_transport w uk ke)
  exact divides_trans w hi pg ((reverse_factor w nq hu qu).mpr unit)

/-- Every divisor hit is realized by the norm of a divisor of x+i.
    The order comparison uses all realizations of both divisors. -/
theorem op_divisors (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xi : IntrinsicSum Q x i z) :
    (∀ d, rc_count Q e o d →
      (∃ g, CommonGenerator Q e o i d z g) ∧
      (∀ g, CommonGenerator Q e o i d z g → (CountDvd Q e o d b ↔ NormAt Q e o g d)) ∧
      (CountDvd Q e o d b ↔ ∃ g, Gaussian Q e o i g ∧ Divides Q e o i g z ∧ NormAt Q e o g d)) ∧
    ∀ p q n m, Gaussian Q e o i p → Gaussian Q e o i q →
      Divides Q e o i p z → Divides Q e o i q z → NormAt Q e o p n → NormAt Q e o q m →
      (CountDvd Q e o n m ↔ Divides Q e o i p q) := by
  obtain ⟨hz,zb,_⟩ := op_line w hi hx xx ae xi
  refine ⟨?_,fun _ _ _ _ => op_reflect w hi hx xi zb (roc_live w (count_mul w hx hx xx) ae)⟩
  intro d hd
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi (gaussian_real w hi (.inl hd)) hz
  refine ⟨⟨g,gen⟩,fun _ h => ⟨op_lift w hi hx xi zb hd h,
    fun norm => op_norm_dvd w hi h.2.2.1 norm zb⟩,?_,?_⟩
  · exact fun db => ⟨g,gen.1,gen.2.2.1,op_lift w hi hx xi zb hd gen db⟩
  rintro ⟨_,_,gz,gd⟩
  exact op_norm_dvd w hi gz gd zb

end

#print axioms op_signed
#print axioms op_coordinates
#print axioms op_pull
#print axioms op_scalar
#print axioms op_lift
#print axioms op_norm_dvd
#print axioms op_reflect
#print axioms op_divisors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
