import RHDefectOrder
import RHProjectionLaws
import RHTwoFive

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


/-- For nonzero n the squared norm of the root vector is nonzero.
    The removed norm is t times the original norm and the total energy
    per n is the unique number H satisfying (1-2t)H = 2. -/
def DefectMinimum (Q : X → X → Prop) (e o m n : X) : Prop :=
  ∀ u v, Aligned Q e v → am_mul Q e o u v n →
    ∃ p j q t i A r b d H, am_star Q e o u p ∧
      hs_pair Q e o true v p v p j ∧ hs_read Q e o true v p e m q t ∧
      PolarMinimum Q e o v p e m q t ∧
      IntrinsicSum Q e e i ∧ am_mul Q e o t j A ∧ IntrinsicSum Q A A r ∧
      IntrinsicSum Q n n b ∧ IntrinsicSum Q b r j ∧
      IntrinsicSum Q d t q ∧ hs_div Q e o j n H ∧ am_mul Q e o d H i ∧
      (∀ J, am_mul Q e o d J i → J = H) ∧ DefectScale Q e o t H ∧
      (t = o ↔ am_star Q e o u v)

theorem defect_normalized (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (nn : am_star Q e o n n) (live : ¬ SameRow Q n o) (rj : Aligned Q e j)
    (qt : IntrinsicSum Q q t e) (tj : am_mul Q e o t j a)
    (aa : IntrinsicSum Q a a r) (nb : IntrinsicSum Q n n b) (br : IntrinsicSum Q b r j)
    (ee : IntrinsicSum Q e e i) :
    ∃ d H, IntrinsicSum Q d t q ∧ hs_div Q e o j n H ∧ am_mul Q e o d H i ∧
      (∀ J, am_mul Q e o d J i → J = H) := by
  have group := an_group w
  have rn := am_star_axis w nn
  have rt := ad_axis w tj
  obtain ⟨d,td⟩ := group.reversible.onto t q
  have rd := az_diff_axis w rt (az_diff_axis w rt am_unit (an_swap w qt)) td
  obtain ⟨_,dj,_⟩ := am_total w rd j
  obtain ⟨_,qj,_⟩ := am_total w (az_diff_axis w rt am_unit (an_swap w qt)) j
  have sum := az_rotate w (ad_right w group (an_swap w td) dj tj qj) aa
    (ad_right w group qt qj tj am_one_left)
  have db := am_move w dj am_refl am_refl
    (group.cancel (an_swap w sum) (an_swap w br) am_refl)
  obtain ⟨H,hn⟩ := ap_divide w rn rj live
  have zero := group.reversible.toProbeSum.zero group.origin
  have ni : ¬ SameRow Q i o := fun h => am_one_live w (ri_half_unique w ee (zero o).1 h)
  obtain ⟨z,dh,_⟩ := am_total w rd H
  have mn := am_compose w dh hn db
  obtain ⟨_,im,_⟩ := am_total w (an_sum_axis w am_unit am_unit ee) n
  have ib := am_move w im am_refl am_refl
    (group.single (ad_right w group ee am_one_left am_one_left im) nb)
  have zi := (am_cancel w live (aq_comm w mn rn) (aq_comm w ib rn)).mpr am_refl
  have di := am_move w dh am_refl am_refl zi
  have nd := fun h => ni ((am_zero w di).mpr (.inl h))
  exact ⟨d,H,an_swap w td,(hs_div_exact w rn live).mpr hn,di,
    fun _ prod => pin (rw_exact pin (ad_axis w hn)) ((am_cancel w nd prod di).mpr am_refl)⟩

theorem defect_minimum (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (em : IntrinsicSum Q e m o) (sq : ro_real_square Q e o n) (live : ¬ SameRow Q n o) :
    DefectMinimum Q e o m n := by
  have nn := ro_self w sq
  intro u v rv uv
  obtain ⟨l,ul⟩ := (an_group w).reversible.onto u v
  obtain ⟨_,b,_,_,_,_,j,_,r,p,m',i,g,_,_,_,_,_,A,_,_,_,_,_,_,_,_,_,nb,br,_,up,em',ee,
    _,⟨h,gh,gr⟩,xx,yy,xp,_,removed,_,_,aa,_,az⟩ := projected_energy w nn rv uv ul
  have eq := pin (rw_exact pin (az_diff_axis w am_unit (am_null w) em))
    ((an_group w).cancel em' em am_refl)
  subst m'
  have nj : ¬ SameRow Q j o := fun eq => live ((am_zero w uv).mpr
    (.inr ((hs_anisotropic w).mp ((hs_zero w xx).mp eq)).1))
  have ni : ¬ SameRow Q i o := fun eq => am_one_live w
    ((hs_anisotropic w).mp ((hs_zero w yy).mp eq)).1
  have rj := hs_axis w xx
  have ri := hs_axis w yy
  obtain ⟨t,tj⟩ := ap_divide w rj (hs_axis w removed) nj
  obtain ⟨z,ji,_⟩ := am_total w rj i
  have nz := aq_live w ji nj ni
  obtain ⟨_,ia,_⟩ := am_total w ri A
  have ir := am_move w ia am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) ee am_one_left am_one_left ia) aa)
  obtain ⟨_,tz,_⟩ := am_total w (ad_axis w tj) z
  have tr := am_move w tz am_refl am_refl
    (am_rev (am_assoc w tj ji (aq_comm w ir (am_closed w tj rj)) tz))
  obtain ⟨q,tq⟩ := (an_group w).reversible.onto t e
  have qt := an_swap w tq
  have read : hs_read Q e o true v p e m q t :=
    ⟨j,i,g,h,z,r,xx,yy,xp,hs_swap w xp gh,ji,gr,nz,
      (hs_div_exact w (am_closed w ji ri) nz).mpr tr,qt⟩
  obtain ⟨d,H,dt,div,di,only⟩ := defect_normalized w pin nn live rj qt tj aa nb br ee
  refine ⟨p,j,q,t,i,A,r,b,d,H,up,xx,read,polar_minimum w pin read,ee,tj,aa,nb,br,
    dt,div,di,only,
    ⟨ad_axis w tj,ro_quot w sq (compact_square w xx) live
      ((hs_div_exact w (am_star_axis w nn) live).mp div),d,q,i,dt,qt,ee,di⟩,?_,?_⟩
  · intro eq
    subst t
    exact az.mp ((am_zero w tj).mpr (.inl am_refl))
  intro adj
  exact pin (rw_exact pin (am_null w)) (((am_zero w tj).mp (az.mpr adj)).resolve_right nj)

/-- Both comparisons use the same anti-diagonal pole (1,m) and the
    same compact face. The two norms are constructed on the frame. -/
def PrimeMinima (Q : X → X → Prop) (e o i : X) : Prop :=
  ∃ p q n h d m, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
    IntrinsicSum Q n n d ∧ IntrinsicSum Q d e h ∧
    PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q h ∧ IntrinsicSum Q e m o ∧
    DefectMinimum Q e o m n ∧ DefectMinimum Q e o m h ∧
    ∀ t H s J, DefectScale Q e o t H → DefectScale Q e o s J →
      ((∃ k, IntrinsicSum Q H k J ∧ ro_real_square Q e o k) ↔
        ∃ g, IntrinsicSum Q t g s ∧ ro_real_square Q e o g)

theorem prime_minima (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) : PrimeMinima Q e o i := by
  obtain ⟨p,q,n,h,d,ei,two,ni,four,five,hp,hq,pn,qh,_⟩ := two_five w pin hi
  obtain ⟨m,em,_⟩ := (an_group w).inverse e
  exact ⟨p,q,n,h,d,m,ei,two,ni,four,five,hp,hq,pn,qh,em,
    defect_minimum w pin em (ro_diag w (norm_pair_axis w pn))
      (fun eq => hp.2.1 ((norm_zero w pn).mp eq)),
    defect_minimum w pin em (ro_diag w (norm_pair_axis w qh))
      (fun eq => hq.2.1 ((norm_zero w qh).mp eq)),
    fun _ _ _ _ first second => (defect_order w first second).2⟩

theorem minima_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ PrimeMinima Q e o i ∧
      hs_member K L (PrimeMinima Q e o i) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := prime_minima w pin hi
  exact ⟨e,o,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

#print axioms defect_normalized
#print axioms defect_minimum
#print axioms prime_minima
#print axioms minima_from_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
