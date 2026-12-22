import SplitWitness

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

/-- A common divisor of the two faces has norm dividing both
    the trace 2x and x²+1. It therefore divides two, hence x
    at an even input. Subtracting x² leaves the unit. -/
theorem op_face_separate (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) (hc : Gaussian Q e o i c)
    (cz : Divides Q e o i c z) (ct : Divides Q e o i c t) : LatticeUnit Q e o i c := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  obtain ⟨m,cm,hm⟩ := gaussian_norm w hi hc
  have mn := op_norm_dvd w hi cz cm zn
  obtain ⟨s,sum⟩ := plus z t
  have trace := gaussian_trace w hi (.inl hx) one ie xi zt sum
  have hs := count_add w hx hx trace
  have ms := (op_scalar w hi hx xi hc cz cm hs).mp ((multiples_linear w hi c).1 cz ct sum)
  obtain ⟨r,_,sx⟩ := cd_mul w hs hx
  obtain ⟨p,nn⟩ := plus n n
  have aa := ad_right w law trace xx xx sx
  have rd := raq_medial w ae ae aa two nn
  have mr := cd_trans w ms (show CountDvd Q e o s r from ⟨x,hx,sx⟩)
  have md := cd_diff w hm (rc_succ (count_one w) two) mr (cd_add w mn mn nn) rd
  have ma := cd_trans w (cd_trans w md dx) (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
  obtain ⟨v,hv,mv⟩ := cd_diff w hm (count_one w) ma mn ae
  exact (unit_iff_norm w hi hc).mpr (row_norm_transport w cm (factor_one w hm hv mv).1)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If every common Gaussian divisor is a unit, the two factors
    generate the unit together. Cancelling g leaves h in the quotient. -/
theorem op_face_pair (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hg : Gaussian Q e o i g) (hh : Gaussian Q e o i h)
    (separate : ∀ c, Gaussian Q e o i c → Divides Q e o i c g → Divides Q e o i c h →
      LatticeUnit Q e o i c)
    (gu : Divides Q e o i g u) (hu : Divides Q e o i h u) (gh : am_mul Q e o g h v) :
    Divides Q e o i v u := by
  obtain ⟨c,hc,cg,ch,gen⟩ := row_euclidean_generator w hi hg hh
  obtain ⟨_,d,hd,cd⟩ := separate c hc cg ch
  have unit : ∀ S, LinearSet Q e o i S → S h → S g → S e :=
    fun S lin sh sg => lin.2 hd (gen S lin sg sh) (am_reverse w cd)
  obtain ⟨x,hx,gx⟩ := gu
  obtain ⟨y,hy,hy'⟩ := generator_cancel w hi unit hx gx hu
  exact ⟨y,hy,am_compose w gh hy' gx⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Read the norm of a common generator against one chosen
    face. No representative of an associate class is selected. -/
def OPFaceRead (Q : X → X → Prop) (e o i z u p : X) : Prop :=
  ∃ g, CommonGenerator Q e o i u z g ∧ NormAt Q e o g p

theorem op_face_read (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) (hu : Gaussian Q e o i u) :
    ∃ p, rc_count Q e o p ∧ OPFaceRead Q e o i z u p := by
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi hu hz
  obtain ⟨p,gp,hp⟩ := gaussian_norm w hi gen.1
  exact ⟨p,hp,g,gen,gp⟩

theorem op_face_count (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (read : OPFaceRead Q e o i z u p) : rc_count Q e o p := by
  obtain ⟨g,gen,gp⟩ := read
  obtain ⟨s,gs,hs⟩ := gaussian_norm w hi gen.1
  exact count_move w hs (norm_unique w gs gp)

theorem op_face_norm_star (w : rw_marked Q e o f M D P)
    (zn : NormAt Q e o z n) (zt : am_star Q e o z t) : NormAt Q e o t n := by
  obtain ⟨s,zs,prod⟩ := zn
  have zt' := am_move w prod am_refl (am_star_congr w zs zt am_refl) am_refl
  exact ⟨z,am_star_rev w zt,aq_comm w zt' (am_star_axis w (am_star_rev w zt))⟩

/-- Enlarging the point under divisibility can only enlarge
    the common divisor. This includes changing its generator. -/
theorem op_face_order (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (first : OPFaceRead Q e o i z u p) (second : OPFaceRead Q e o i z v q)
    (uv : Divides Q e o i u v) : CountDvd Q e o p q := by
  obtain ⟨g,a,gp⟩ := first
  obtain ⟨h,b,hq⟩ := second
  exact op_norm_dvd w hi (common_greatest w hi b (divides_trans w hi a.2.1 uv) a.2.2.1) gp hq

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Pull the product of the two faces back to the two common
    generators, keeping the test point fixed throughout. -/
theorem op_face_pull (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : Gaussian Q e o i z) (zt : am_star Q e o z t)
    (zn : NormAt Q e o z n) (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (first : CommonGenerator Q e o i u z g) (second : CommonGenerator Q e o i u t h)
    (gh : am_mul Q e o g h v) : Divides Q e o i u v := by
  obtain ⟨s,zs,prod⟩ := zn
  have ht := gaussian_star w hi hz zt
  have zt' := am_move w prod am_refl (am_star_congr w zs zt am_refl) am_refl
  obtain ⟨k,uk,m⟩ := un
  obtain ⟨b,tg,_⟩ := am_total w (gaussian_axis w ht) g
  have ub := op_pull w hi first ht (aq_comm w zt' (gaussian_axis w ht))
    ⟨k,gaussian_star w hi hu uk,m⟩ tg
  exact op_pull w hi second first.1 (aq_comm w tg (gaussian_axis w first.1)) ub gh

/-- For even x the two common generators also divide the point
    jointly. Their norms recover the two complementary factors. -/
theorem op_face_product (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (left : OPFaceRead Q e o i z u p) (right : OPFaceRead Q e o i t u q) :
    am_mul Q e o p q n := by
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  obtain ⟨g,first,gp⟩ := left
  obtain ⟨h,second,hq⟩ := right
  obtain ⟨v,gh,_⟩ := am_total w (gaussian_axis w first.1) h
  obtain ⟨m,vm,_⟩ := gaussian_norm w hi (gaussian_mul w hi first.1 second.1 gh)
  have uv := op_face_pull w hi hz zt zn hu un first second gh
  have vu := op_face_pair w hi first.1 second.1 (fun _ hc cg ch =>
    op_face_separate w hi two hx xx ae dx xi zt hc (divides_trans w hi cg first.2.2.1)
      (divides_trans w hi ch second.2.2.1)) first.2.1 second.2.1 gh
  have mn := cd_antisymm w (op_norm_dvd w hi vu vm un) (op_norm_dvd w hi uv un vm)
  exact norm_mul w gp hq gh (row_norm_transport w vm mn)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Divisibility on both sides of equal products is equality. -/
theorem op_face_match (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hr : rc_count Q e o r)
    (hs : rc_count Q e o s) (nn : ¬ SameRow Q n o)
    (pq : am_mul Q e o p q n) (rs : am_mul Q e o r s n)
    (pr : CountDvd Q e o p r) (qs : CountDvd Q e o q s) :
    SameRow Q r p ∧ SameRow Q s q := by
  have np : ¬ SameRow Q p o := fun po => nn ((am_zero w pq).mpr (.inl po))
  have nq : ¬ SameRow Q q o := fun qo => nn ((am_zero w pq).mpr (.inr qo))
  obtain ⟨j,_,qr⟩ := cd_mul w hq hr
  have jn := op_pair_dvd w hr hr qs (cd_self w hr) qr (aq_comm w rs (cd_axis w hs))
  have rp := cd_antisymm w (op_unscale w nq hr qr (aq_comm w pq (cd_axis w hq)) jn) pr
  exact ⟨rp,(am_cancel w np (am_move w rs rp am_refl am_refl) pq).mpr am_refl⟩

/-- Given a split, lift the first factor on the unit column and
    reverse only its cofactor. The two faces read the prescribed
    split at the resulting point, including for repeated factors. -/
theorem op_face_realize (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n) :
    ∃ u, Gaussian Q e o i u ∧ NormAt Q e o u n ∧
      OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u q := by
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have nn := roc_live w (count_mul w hx hx xx) ae
  have np : ¬ SameRow Q p o := fun po => nn ((am_zero w pq).mpr (.inl po))
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi (gaussian_real w hi (.inl hp)) hz
  have gp := op_lift w hi hx xi zn hp gen ⟨q,hq,pq⟩
  obtain ⟨k,hk,gk⟩ := id gen.2.2.1
  obtain ⟨b,kb,_⟩ := gaussian_norm w hi hk
  have kq := row_norm_transport w kb ((am_cancel w np (norm_mul w gp kb gk zn) pq).mpr am_refl)
  obtain ⟨h,_,kh,_,_⟩ := am_star_total w (gaussian_axis w hk)
  have hh := gaussian_star w hi hk kh
  have hn := op_face_norm_star w kq kh
  have ht := divides_star w hi (show Divides Q e o i k z from
    ⟨g,gen.1,aq_comm w gk (gaussian_axis w hk)⟩) kh zt
  obtain ⟨u,gh,_⟩ := am_total w (gaussian_axis w gen.1) h
  have hu := gaussian_mul w hi gen.1 hh gh
  obtain ⟨l,ul,_⟩ := gaussian_norm w hi hu
  have un := row_norm_transport w ul (am_congr w (norm_mul w gp hn gh ul) pq am_refl am_refl)
  obtain ⟨r,hr,c,first,cr⟩ := op_face_read w hi hz hu
  obtain ⟨s,hs,v,second,vs⟩ := op_face_read w hi (gaussian_star w hi hz zt) hu
  have rs := op_face_product w hi two hx xx ae dx xi zt hu un ⟨c,first,cr⟩ ⟨v,second,vs⟩
  have pr := op_norm_dvd w hi (common_greatest w hi first ⟨h,hh,gh⟩ gen.2.2.1) gp cr
  have qs := op_norm_dvd w hi (common_greatest w hi second
    ⟨g,gen.1,aq_comm w gh (gaussian_axis w hh)⟩ ht) hn vs
  obtain ⟨rp,sq⟩ := op_face_match w hq hr hs nn pq rs pr qs
  exact ⟨u,hu,un,⟨c,first,row_norm_transport w cr rp⟩,v,second,row_norm_transport w vs sq⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Equal first readings fix the second by cancellation. Use the
    original unit column for the first generator and the adjoint
    column for the second. Together the generators divide v. -/
theorem op_face_follow (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (hv : Gaussian Q e o i v) (vn : NormAt Q e o v n)
    (left : OPFaceRead Q e o i z u p) (right : OPFaceRead Q e o i z v q)
    (eq : SameRow Q p q) : Divides Q e o i u v := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have nn := roc_live w (count_mul w hx hx xx) ae
  have ht := gaussian_star w hi hz zt
  obtain ⟨r,hr,h,uh,hr'⟩ := op_face_read w hi ht hu
  obtain ⟨s,_,b,vb,bs⟩ := op_face_read w hi ht hv
  have pr := op_face_product w hi two hx xx ae dx xi zt hu un left ⟨h,uh,hr'⟩
  have qs := op_face_product w hi two hx xx ae dx xi zt hv vn right ⟨b,vb,bs⟩
  have np : ¬ SameRow Q p o := fun po => nn ((am_zero w pr).mpr (.inl po))
  have rs := (am_cancel w np pr (am_move w qs (am_rev eq) am_refl am_refl)).mpr am_refl
  have hp := op_face_count w hi left
  obtain ⟨g,ug,gp⟩ := left
  obtain ⟨c,vc,cq⟩ := right
  have gc := (op_reflect w hi hx xi zn nn ug.1 vc.1 ug.2.2.1 vc.2.2.1 gp cq).mp
    (cd_move w (cd_self w hp) am_refl eq)
  obtain ⟨j,_,hj,_,_⟩ := am_star_total w (gaussian_axis w uh.1)
  obtain ⟨k,_,bk,_,_⟩ := am_star_total w (gaussian_axis w vb.1)
  have jk := (op_reflect w hi hx xi zn nn (gaussian_star w hi uh.1 hj) (gaussian_star w hi vb.1 bk)
    (divides_star w hi uh.2.2.1 hj (am_star_rev w zt))
    (divides_star w hi vb.2.2.1 bk (am_star_rev w zt))
    (op_face_norm_star w hr' hj) (op_face_norm_star w bs bk)).mp
    (cd_move w (cd_self w hr) am_refl rs)
  have hb := divides_star w hi jk (am_star_rev w hj) (am_star_rev w bk)
  obtain ⟨l,gh,_⟩ := am_total w (gaussian_axis w ug.1) h
  have ul := op_face_pull w hi hz zt zn hu un ug uh gh
  exact divides_trans w hi ul (op_face_pair w hi ug.1 uh.1 (fun _ hw wg wh =>
    op_face_separate w hi two hx xx ae dx xi zt hw (divides_trans w hi wg ug.2.2.1)
      (divides_trans w hi wh uh.2.2.1)) (divides_trans w hi gc vc.2.1) (divides_trans w hi hb vb.2.1) gh)

/-- One reading on the fixed face classifies the points of this
    norm up to a lattice unit. -/
theorem op_face_class (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t)
    (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (hv : Gaussian Q e o i v) (vn : NormAt Q e o v n)
    (left : OPFaceRead Q e o i z u p) (right : OPFaceRead Q e o i z v q) :
    SameRow Q p q ↔ Associate Q e o i u v := by
  constructor
  · intro eq
    obtain ⟨k,hk,uk⟩ := op_face_follow w hi two hx xx ae dx xi zt hu un hv vn left right eq
    have vu := op_face_follow w hi two hx xx ae dx xi zt hv vn hu un right left (am_rev eq)
    have nu : ¬ SameRow Q u o := fun uo => roc_live w (count_mul w hx hx xx) ae ((norm_zero w un).mpr uo)
    exact ⟨k,(reverse_factor w nu hk uk).mp vu,aq_comm w uk (gaussian_axis w hk)⟩
  intro assoc
  obtain ⟨s,hs,sv⟩ := associate_back w assoc
  obtain ⟨r,hr,ru⟩ := assoc
  exact cd_antisymm w
    (op_face_order w hi left right ⟨r,hr.1,aq_comm w ru (gaussian_axis w hu)⟩)
    (op_face_order w hi right left ⟨s,hs.1,aq_comm w sv (gaussian_axis w hv)⟩)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Every point on this Gaussian norm has the class of the
    original point or its adjoint. -/
def OPTwoFaces (Q : X → X → Prop) (e o i z t : X) : Prop :=
  ∀ u n, Gaussian Q e o i u → NormAt Q e o z n → NormAt Q e o u n →
    Associate Q e o i z u ∨ Associate Q e o i t u

/-- The original point reads the entire norm. Its adjoint
    reads the unit. These are distinct at a positive input. -/
theorem op_face_ends (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) :
    OPFaceRead Q e o i z z n ∧ OPFaceRead Q e o i z t e := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have zz := divides_self w hi hz
  obtain ⟨g,gen⟩ := row_euclidean_generator w hi (gaussian_star w hi hz zt) hz
  have unit := op_face_separate w hi two hx xx ae dx xi zt gen.1 gen.2.2.1 gen.2.1
  exact ⟨⟨z,⟨hz,zz,zz,fun _ _ sz _ => sz⟩,zn⟩,g,gen,unit_norm w hi unit⟩

/-- At a positive even input the two faces exhaust all classes
    exactly when the norm image is immediate. -/
theorem op_face_only (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) (dx : CountDvd Q e o d x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) :
    (¬ Associate Q e o i z t) ∧ (CountCover Q e o n ↔ OPTwoFaces Q e o i z t) := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  have zn := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have ht := gaussian_star w hi hz zt
  have tn := op_face_norm_star w zn zt
  obtain ⟨top,unit⟩ := op_face_ends w hi two hx xx ae dx xi zt
  have hn := rc_succ (count_mul w hx hx xx) ae
  have ne : ¬ SameRow Q n e := fun eq => aq_live w xx nx nx
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have classify {u v p q : X} (hu : Gaussian Q e o i u) (un : NormAt Q e o u n)
    (hv : Gaussian Q e o i v) (vn : NormAt Q e o v n) (left : OPFaceRead Q e o i z u p)
    (right : OPFaceRead Q e o i z v q) : SameRow Q p q ↔ Associate Q e o i u v :=
    op_face_class w hi two hx xx ae dx xi zt hu un hv vn left right
  refine ⟨fun assoc => ne ((classify hz zn ht tn top unit).mpr assoc),?_⟩
  constructor
  · intro cover u m hu zm um
    have un := row_norm_transport w um (norm_unique w zm zn)
    obtain ⟨p,hp,g,gen,gp⟩ := op_face_read w hi hz hu
    have read : OPFaceRead Q e o i z u p := ⟨g,gen,gp⟩
    have pn := op_norm_dvd w hi gen.2.1 gp un
    rcases cover.2.2 p hp ((count_image_order w hn).mp pn) with back|full
    · exact .inl ((classify hz zn hu un top read).mp (cd_antisymm w (back (cd_self w hp)) pn))
    exact .inr ((classify ht tn hu un unit read).mp (am_rev ((count_image_top w hp).mp full)))
  intro only
  refine ⟨count_image_inside w hn,fun full => ne ((count_image_top w hn).mp full),?_⟩
  intro p hp sub
  obtain ⟨q,hq,pq⟩ := (count_image_order w hn).mpr sub
  obtain ⟨u,hu,un,read,_⟩ := op_face_realize w hi two hx xx ae dx xi zt hp hq pq
  rcases only u n hu zn un with first|second
  · have np := (classify hz zn hu un top read).mpr first
    exact .inl ((count_image_order w hp).mp (cd_move w (cd_self w hn) am_refl np))
  exact .inr ((count_image_top w hp).mpr (am_rev ((classify ht tn hu un unit read).mpr second)))

end

#print axioms op_face_separate
#print axioms op_face_pair
#print axioms OPFaceRead
#print axioms op_face_read
#print axioms op_face_count
#print axioms op_face_norm_star
#print axioms op_face_order
#print axioms op_face_pull
#print axioms op_face_product
#print axioms op_face_match
#print axioms op_face_realize
#print axioms op_face_follow
#print axioms op_face_class
#print axioms OPTwoFaces
#print axioms op_face_ends
#print axioms op_face_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
