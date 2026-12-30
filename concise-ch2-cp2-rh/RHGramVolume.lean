import RHVolumeAction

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
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

/-- Cyclically permute the three columns without changing the reading. -/
theorem hp_rotate_det (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A B C d) : hp_det Q e o B C A d := by
  obtain ⟨ha,hb,hc,T,ab,ct⟩ := vol
  obtain ⟨U,bc⟩ := hp_total w hb C
  exact ⟨hb,hc,ha,U,bc,hp_cyclic w ha hb hc ab bc ct⟩

/-- Transposing exchanges two positive terms in the cofactor expansion.
    The first cofactor and both subtracted terms are unchanged. -/
theorem hp_transpose_det (w : rw_marked Q e o f M D P)
    (vol : hp_det Q e o A B C d) :
    hp_det Q e o (A.1,B.1,C.1) (A.2.1,B.2.1,C.2.1) (A.2.2,B.2.2,C.2.2) d := by
  obtain ⟨hb,hc,ha,T,bc,at'⟩ := hp_rotate_det w vol
  obtain ⟨i,j,k,l,ai,bj,ck,jk,il⟩ := at'
  obtain ⟨rfg,rdi,fg,di,df⟩ := bc.2.1
  obtain ⟨rdh,reg,dh,eg,ed⟩ := bc.2.2
  obtain ⟨p,_,_,hc',bi,bh⟩ := hp_minor_total w hc.2.1 ha.2.1 C.2.2 A.2.2
  obtain ⟨q,_,_,bf,ec,eb⟩ := hp_minor_total w ha.2.1 hb.2.1 A.2.2 B.2.2
  have switch {a b x y u z : X} (ax : am_mul Q e o a x y) (by' : am_mul Q e o b y u)
      (bx : am_mul Q e o b x z) : am_mul Q e o a z u := by
    obtain ⟨_,az,_⟩ := am_total w (ad_axis w ax) z
    exact am_move w az am_refl am_refl (am_rev (az_actions w (ap_star_add w) ax by' bx az))
  obtain ⟨a,bfg,_⟩ := am_total w ha.2.1 rfg
  obtain ⟨b,bdi,_⟩ := am_total w ha.2.1 rdi
  obtain ⟨c,cdh,_⟩ := am_total w ha.2.2 rdh
  obtain ⟨r,ceg,_⟩ := am_total w ha.2.2 reg
  obtain ⟨u,dp,_⟩ := am_total w hb.1 p
  obtain ⟨v,gq,_⟩ := am_total w hc.1 q
  have bj' := ag_distrib w df bdi bj bfg
  have ck' := ag_distrib w ed ceg ck cdh
  have dp' := ag_distrib w bh (switch di bdi bi) dp (switch dh cdh (aq_comm w hc' ha.2.2))
  have gq' := ag_distrib w eb
    (switch (aq_comm w eg hc.1) ceg (aq_comm w ec ha.2.2)) gq
    (switch (aq_comm w fg hc.1) bfg bf)
  have group := an_group w
  obtain ⟨_,br⟩ := group.reversible.toProbeSum.total b r
  obtain ⟨_,ac⟩ := group.reversible.toProbeSum.total a c
  obtain ⟨_,uv⟩ := group.reversible.toProbeSum.total u v
  have eq := group.cancel (raq_medial w dp' gq' br uv (an_swap w ac))
    (raq_medial w bj' ck' br jk ac) am_refl
  have rot : hp_det Q e o (A.2.1,B.2.1,C.2.1) (A.2.2,B.2.2,C.2.2) (A.1,B.1,C.1) d :=
    ⟨⟨ha.2.1,hb.2.1,hc.2.1⟩,⟨ha.2.2,hb.2.2,hc.2.2⟩,⟨ha.1,hb.1,hc.1⟩,(T.1,p,q),
     ⟨hp_transpose w hc.2.1 bc.1,⟨_,_,hc',bi,bh⟩,⟨_,_,bf,ec,eb⟩⟩,
     i,u,v,l,ai,dp,gq,(ag_rows w am_refl am_refl eq).mp uv,il⟩
  exact hp_rotate_det w (hp_rotate_det w rot)

/-- The correction on the last two coordinates contributes its sign
    twice. Only conjugation survives on the three-column determinant. -/
theorem hp_correct_det (w : rw_marked Q e o f M D P) (vol : hp_det Q e o A B C d)
    (au : hp_correct Q e o sign A U) (bv : hp_correct Q e o sign B V)
    (cz : hp_correct Q e o sign C Z) (hu : hp_axes Q e U)
    (hv : hp_axes Q e V) (hz : hp_axes Q e Z) (dm : am_star Q e o d m) :
    hp_det Q e o U V Z m := by
  obtain ⟨_,hb,hc,T,ab,ct⟩ := vol
  obtain ⟨W,tw,hw⟩ := hp_correct_total w sign (hp_wedge_axes w hb ab)
  obtain ⟨x,cx⟩ := hp_coords_total w hc
  obtain ⟨y,wy⟩ := hp_coords_total w hw
  have cw := hp_evaluate w cx wy tw ct
  have wz := hp_read_dot w wy cx (hp_correct_rev w cz) (hs_swap w cw dm)
  exact ⟨hu,hv,hz,W,hp_correct_wedge w au bv tw ab,hp_dot_swap w hz wz⟩

/-- A column of the Gram matrix, with the variable vector in the first
    slot. This is the transpose of the convention with first slot on rows. -/
def hp_gram_column (Q : X → X → Prop) (e o : X) (sign : Bool)
    (a x b y c z l u : X) (T : X × X × X) : Prop :=
  hs_pair Q e o sign l u a x T.1 ∧ hs_pair Q e o sign l u b y T.2.1 ∧
    hs_pair Q e o sign l u c z T.2.2

/-- The mixed three-column Gram determinant is the first determinant
    times the adjoint of the second. No independence or nonnull condition
    on either triple is required. -/
theorem hp_mixed_gram_det (w : rw_marked Q e o f M D P)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y) (cz : hp_coords Q e o f C z)
    (fu : hp_coords Q e o f F u) (gv : hp_coords Q e o f G v) (hs : hp_coords Q e o f H s)
    (vol : hp_det Q e o A B C d) (other : hp_det Q e o F G H i) (dm : am_star Q e o d m)
    (fl : hp_gram_column Q e o sign A.1 x B.1 y C.1 z F.1 u I)
    (gl : hp_gram_column Q e o sign A.1 x B.1 y C.1 z G.1 v J)
    (hl : hp_gram_column Q e o sign A.1 x B.1 y C.1 z H.1 s N) :
    hp_det Q e o I J N r ↔ am_mul Q e o i m r := by
  obtain ⟨U,au,hu⟩ := hp_correct_total w sign ax.1
  obtain ⟨V,bv,hv⟩ := hp_correct_total w sign by'.1
  obtain ⟨Z,cl,hz⟩ := hp_correct_total w sign cz.1
  have det := hp_transpose_det w (hp_correct_det w vol au bv cl hu hv hz dm)
  have col {R S : X × X × X} {k : X} (rk : hp_coords Q e o f R k)
      (col' : hp_gram_column Q e o sign A.1 x B.1 y C.1 z R.1 k S) :
      hp_mulVec Q e o (U.1,V.1,Z.1) (U.2.1,V.2.1,Z.2.1) (U.2.2,V.2.2,Z.2.2) R S :=
    ⟨hp_read_dot w rk ax (hp_correct_rev w au) col'.1,
     hp_read_dot w rk by' (hp_correct_rev w bv) col'.2.1,
     hp_read_dot w rk cz (hp_correct_rev w cl) col'.2.2⟩
  exact (hp_volume_exact w det other (col fu fl) (col gv gl) (col hs hl)).trans
    ⟨fun h => aq_comm w h (hp_det_axis w other),fun h => aq_comm w h (hp_det_axis w det)⟩

theorem hp_gram_det (w : rw_marked Q e o f M D P)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y) (cz : hp_coords Q e o f C z)
    (vol : hp_det Q e o A B C d) (dm : am_star Q e o d m)
    (aa : hp_gram_column Q e o sign A.1 x B.1 y C.1 z A.1 x I)
    (bb : hp_gram_column Q e o sign A.1 x B.1 y C.1 z B.1 y J)
    (cc : hp_gram_column Q e o sign A.1 x B.1 y C.1 z C.1 z N) :
    hp_det Q e o I J N r ↔ am_mul Q e o d m r :=
  hp_mixed_gram_det w ax by' cz ax by' cz vol vol dm aa bb cc

/-- Build the Gram matrix on every triple and evaluate the norm of the
    volume at every scale. Zero scale and dependent triples are included. -/
theorem hp_gram_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (ax : hp_coords Q e o f A x) (by' : hp_coords Q e o f B y) (cz : hp_coords Q e o f C z)
    (rl : Aligned Q e l) :
    ∃ I J N d m r k p a b t,
      hp_gram_column Q e o sign A.1 x B.1 y C.1 z A.1 x I ∧
      hp_gram_column Q e o sign A.1 x B.1 y C.1 z B.1 y J ∧
      hp_gram_column Q e o sign A.1 x B.1 y C.1 z C.1 z N ∧
      hp_det Q e o A B C d ∧ am_star Q e o d m ∧ am_mul Q e o d m r ∧ hp_det Q e o I J N r ∧
      am_star Q e o l k ∧ am_mul Q e o l k p ∧ am_mul Q e o l d a ∧ am_star Q e o a b ∧
      am_mul Q e o a b t ∧ am_mul Q e o p r t := by
  have col {R : X × X × X} {u : X} (ru : hp_coords Q e o f R u) :
      ∃ T, hp_gram_column Q e o sign A.1 x B.1 y C.1 z R.1 u T := by
    obtain ⟨i,ri⟩ := hs_total w sign ru.1.1 ax.1.1 u x
    obtain ⟨j,rj⟩ := hs_total w sign ru.1.1 by'.1.1 u y
    obtain ⟨k,rk⟩ := hs_total w sign ru.1.1 cz.1.1 u z
    exact ⟨(i,j,k),ri,rj,rk⟩
  obtain ⟨I,aa⟩ := col ax
  obtain ⟨J,bb⟩ := col by'
  obtain ⟨N,cc⟩ := col cz
  obtain ⟨d,vol⟩ := hp_det_total w ax.1 by'.1 cz.1
  have rd := hp_det_axis w vol
  obtain ⟨m,_,dm,_⟩ := am_star_total w rd
  obtain ⟨r,dr,_⟩ := am_total w rd m
  obtain ⟨k,rk,lk,_⟩ := am_star_total w rl
  obtain ⟨p,lp,_⟩ := am_total w rl k
  obtain ⟨a,la,_⟩ := am_total w rl d
  obtain ⟨b,kb,_⟩ := am_total w rk m
  obtain ⟨t,pt,_⟩ := am_total w (am_closed w lp rk) r
  exact ⟨I,J,N,d,m,r,k,p,a,b,t,aa,bb,cc,vol,dm,dr,(hp_gram_det w ax by' cz vol dm aa bb cc).mpr dr,
    lk,lp,la,ac_star_product w lk dm la kb,aq_quad w lp dr la kb pt,pt⟩

#print axioms hp_rotate_det
#print axioms hp_transpose_det
#print axioms hp_correct_det
#print axioms hp_mixed_gram_det
#print axioms hp_gram_det
#print axioms hp_gram_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
