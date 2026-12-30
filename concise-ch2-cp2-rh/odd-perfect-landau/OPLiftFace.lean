import OPLiftProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For x=h+h and j the opposite turn, (x+i)(h+j) = (x+j)h + 1.
    One of the two copies of hj cancels ih. -/
theorem op_lift_face_cross (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ij : am_star Q e o i j) (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xi : IntrinsicSum Q x i u) (xj : IntrinsicSum Q x j r) (hj : IntrinsicSum Q h j v)
    (rh : am_mul Q e o r h s) (uv : am_mul Q e o u v t) : IntrinsicSum Q s e t := by
  have law := an_group w
  have ru := ad_axis w uv
  have rx := cd_axis w (count_add w hh hh dbl)
  obtain ⟨neg,inv⟩ := turn_star w hi ij
  obtain ⟨a,xh,_⟩ := am_total w rx h
  obtain ⟨b,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨c,jh,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) h
  obtain ⟨l,uh,_⟩ := am_total w ru h
  obtain ⟨m,xj',_⟩ := am_total w rx j
  obtain ⟨n,uj,_⟩ := am_total w ru j
  have bc := ad_right w law neg ih jh am_zero_left
  have ab := ad_right w law xi xh ih uh
  have ac := ad_right w law xj xh jh rh
  have lc := bezout_translate w bc ab (law.reversible.toProbeSum.zero (ra_origin w) a).2
  have hj' := aq_comm w jh (cd_axis w hh)
  have cc := ad_right w law dbl hj' hj' xj'
  have lm := az_rotate w lc cc ac
  have me := ad_right w law xi xj' inv uj
  exact bezout_translate w me lm (ag_distrib w hj uh uj uv)

/-- The lift is an exact Gaussian product. Writing u=2h+i and p=u·u*,
    multiply u(h−i)=(u*)·h+1 by u to get ph+u=(p+2)h+i. -/
theorem op_lift_face (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (pd : IntrinsicSum Q p d g) (gh : am_mul Q e o g h z)
    (ij : am_star Q e o i j) (xi : IntrinsicSum Q x i u) (hj : IntrinsicSum Q h j v)
    (uu : am_mul Q e o u u k) (zi : IntrinsicSum Q z i y) : am_mul Q e o k v y := by
  have law := an_group w
  have ru := ad_axis w uu
  have hx := count_add w hh hh dbl
  obtain ⟨r,xj⟩ := law.reversible.toProbeSum.total x j
  have ur := ap_star_add w (rc_self w hx) ij xi xj
  obtain ⟨r',ur',prod⟩ := (op_line w hi hx xx ae xi).2.1
  have up := am_move w prod am_refl (am_star_congr w ur' ur am_refl) am_refl
  obtain ⟨s,rh,_⟩ := am_total w (am_star_axis w (am_star_rev w ur)) h
  obtain ⟨t,uv,_⟩ := am_total w ru v
  have se := op_lift_face_cross w hi ij hh dbl xi xj hj rh uv
  obtain ⟨l,_,ph⟩ := cd_mul w (rc_succ (count_mul w hx hx xx) ae) hh
  have lx := ad_right w law pd ph ((ri_double w two).mpr dbl) gh
  have ly := az_rotate w lx xi zi
  obtain ⟨m,kv,_⟩ := am_total w (am_closed w uu ru) v
  have lm := ag_distrib w se (op_reassociate w up rh ph) (am_one_right w ru)
    (op_reassociate w uu uv kv)
  exact am_move w kv am_refl am_refl (law.single lm ly)

/-- The opposite turn, both factors, the square and the final point
    exist together. Every choice gives the same five rows. -/
theorem op_lift_face_exists (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p)
    (pd : IntrinsicSum Q p d g) (gh : am_mul Q e o g h z) :
    ∃ j u v k y, am_star Q e o i j ∧ IntrinsicSum Q x i u ∧ IntrinsicSum Q h j v ∧
      am_mul Q e o u u k ∧ IntrinsicSum Q z i y ∧ am_mul Q e o k v y ∧
      Gaussian Q e o i u ∧ Gaussian Q e o i v ∧ Gaussian Q e o i k ∧ Gaussian Q e o i y ∧
      NormAt Q e o u p ∧
      ∀ j' u' v' k' y', am_star Q e o i j' → IntrinsicSum Q x i u' →
        IntrinsicSum Q h j' v' → am_mul Q e o u' u' k' → am_mul Q e o k' v' y' →
        SameRow Q j' j ∧ SameRow Q u' u ∧ SameRow Q v' v ∧ SameRow Q k' k ∧ SameRow Q y' y := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨j,_,ij,_,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨u,xi⟩ := plus x i
  obtain ⟨v,hj⟩ := plus h j
  obtain ⟨y,zi⟩ := plus z i
  obtain ⟨hu,up,_⟩ := op_line w hi (count_add w hh hh dbl) xx ae xi
  have hv := gaussian_add w (gaussian_real w hi (.inl hh))
    (gaussian_star w hi (gaussian_turn w hi) ij) hj
  obtain ⟨k,uu,_⟩ := am_total w (gaussian_axis w hu) u
  have hk := gaussian_mul w hi hu hu uu
  have kv := op_lift_face w hi two hh dbl xx ae pd gh ij xi hj uu zi
  refine ⟨j,u,v,k,y,ij,xi,hj,uu,zi,kv,hu,hv,hk,gaussian_mul w hi hk hv kv,up,?_⟩
  intro j' u' v' k' y' ij' xi' hj' uu' kv'
  have jj := am_star_congr w ij' ij am_refl
  have same := law.single xi' xi
  have vv := law.single ((ag_rows w am_refl jj am_refl).mp hj') hj
  have kk := am_congr w uu' uu same same
  exact ⟨jj,same,vv,kk,am_congr w kv' kv kk vv⟩

#print axioms op_lift_face_cross
#print axioms op_lift_face
#print axioms op_lift_face_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
