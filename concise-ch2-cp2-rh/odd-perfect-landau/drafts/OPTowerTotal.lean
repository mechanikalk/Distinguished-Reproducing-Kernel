import OPTowerRows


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


/-- A bound on the number of prime rows of the predecessor
    controls the whole exponent v of an odd divisor's reading.
    With V = 2 + 8m this is v³ ≤ V³ · 36 · (2(k+1))². -/
theorem op_tower_total {A Y E C L I V F N B U S T W H R J O : X}
    (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (dl : am_mul Q e o d l E) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hg : rc_count Q e o g) (eg : Smaller Q e o e g) (dg : IntrinsicSum Q d g r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A h p)
    (pe : IntrinsicSum Q p e Y) (zz : IntrinsicSum Q z z Y)
    (hz : rc_count Q e o z) (cz : CountDvd Q e o C z) (oc : ¬ CountDvd Q e o d C)
    (rv : rpow_at Q e o r v a) (read : DivisorRead Q e o C c a)
    (le : IntrinsicSum Q L e r) (few : OPFew Q e o L m)
    (me : am_mul Q e o m E I) (sum : IntrinsicSum Q d I V)
    (ke : IntrinsicSum Q k e F) (ff : IntrinsicSum Q F F U)
    (en : IntrinsicSum Q E e N) (nl : am_mul Q e o N l B)
    (uu : am_mul Q e o U U S) (bs : am_mul Q e o B S T)
    (vv : am_mul Q e o v v W) (vw : am_mul Q e o v W H)
    (sq : am_mul Q e o V V R) (cube : am_mul Q e o V R J)
    (jt : am_mul Q e o J T O) : Within Q e o H O := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  have hE := count_mul w hd hl dl
  have hB := count_mul w (rc_succ hE en) hl nl
  have hF := rc_succ (rpow_count pow) ke
  have hU := count_add w hF hF ff
  have hT := count_mul w hB (count_mul w hU hU uu) bs
  have rows := op_tower_rows w two three four dl hr odd hg eg dg pow first pe zz hz cz oc rv read
    le few me sum
  have hV := rows.1
  have hJ := count_mul w hV (count_mul w hV hV sq) cube
  rcases hs_row_cases w v o with vo|nv
  · exact ⟨O,count_mul w hJ hT jt,an_swap w ((rc_add_zero w ((am_zero w vw).mpr (.inl vo))).mpr am_refl)⟩
  obtain ⟨q,j,y,i,b,x,u,hq,qy,nj,yc,scan,rx,mx,vu⟩ :=
    op_tower_peak w hr rv read rows nv
  have hx := rpow_count rx
  obtain ⟨X',hX,xx⟩ := cd_mul w hx hx
  obtain ⟨Z,_,xc⟩ := cd_mul w hx hX
  have zt := op_tower_bound w two three four hr hg eg dg pow first pe zz hq qy nj
    (cd_trans w yc cz) scan rx ke ff dl en nl xx xc uu bs
  have hv := rpow_count rv
  have hu := count_mul w hV hx mx
  obtain ⟨G,hG,u2⟩ := cd_mul w hu hu
  obtain ⟨K,_,u3⟩ := cd_mul w hu hG
  have wk := op_mul_limits w hu hv vu vu vv u2
  have hk := op_mul_limits w hu (count_mul w hv hv vv) vu wk vw u3
  have jk := aq_quad w mx (aq_quad w mx mx sq xx u2) cube xc u3
  exact within_trans w hk (op_within_mul w hJ zt jk jt)

#print axioms op_tower_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
