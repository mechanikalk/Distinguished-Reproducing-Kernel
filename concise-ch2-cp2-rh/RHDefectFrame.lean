import RHDefectMinimum
import RHBisectorLaws
import RHRealMinor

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

variable {g h A B C D₀ E F G H I J N R S T U V W Y Z : X}

/-- Given uv=n and p=u*, scale (v,p) by u to obtain (n,b) with
    b=uu*. If H is the original diagonal divided by n, the new
    diagonal is H(nb). No phase or square root needs to be selected. -/
theorem root_frame (w : rw_marked Q e o f M D P)
    (live : ¬ SameRow Q n o)
    (uv : am_mul Q e o u v n) (up : am_star Q e o u p)
    (orig : hs_pair Q e o true v p v p j) (div : hs_div Q e o j n H) :
    ∃ b h i, ¬ SameRow Q u o ∧ am_mul Q e o u p b ∧ am_star Q e o b b ∧
      am_mul Q e o n b h ∧ hs_pair Q e o true n b n b i ∧ am_mul Q e o H h i := by
  have ru := ad_axis w uv
  have rp := am_star_axis w (am_star_rev w up)
  have rn := am_closed w uv (hs_args w orig).1
  have nu : ¬ SameRow Q u o := fun z => live ((am_zero w uv).mpr (.inl z))
  obtain ⟨b,ub,_⟩ := am_total w ru p
  have rb := am_closed w ub rp
  have bb := ac_star_product w up (am_star_rev w up) ub (aq_comm w ub rp)
  obtain ⟨h,nb,_⟩ := am_total w rn b
  obtain ⟨i,bj,_⟩ := am_total w rb j
  have hn := (hs_div_exact w rn live).mp div
  have hi := aq_comm w (am_compose w (aq_comm w nb rb) (aq_comm w hn rn) bj) (ad_axis w hn)
  exact ⟨b,h,i,nu,ub,bb,nb,hs_norm w orig up uv ub ub bj,hi⟩

/-- The same product of diagonals clears both quadrances. The energy
    comparison expresses the signed gap as the minor of the two rows
    (diagonal, coordinate product), divided by that same product. -/
theorem gap_minor (w : rw_marked Q e o f M D P)
    (first : DefectScale Q e o t H) (second : DefectScale Q e o s J)
    (rh : Aligned Q e h) (rk : Aligned Q e k)
    (hk : am_mul Q e o H k j) (jh : am_mul Q e o J h i)
    (ij : am_mul Q e o i j N) :
    ∃ g z, IntrinsicSum Q t g s ∧ am_mul Q e o g N z ∧ hp_minor Q e o i h j k z := by
  obtain ⟨_,g,_,ww,tg,gk,add⟩ := (defect_order w first second).1
  obtain ⟨l,kh,_⟩ := am_total w rk h
  obtain ⟨a,hl,_⟩ := am_total w (ad_axis w hk) l
  obtain ⟨b,jl,_⟩ := am_total w (ad_axis w jh) l
  obtain ⟨z,gz,_⟩ := am_total w (ad_axis w gk) N
  have wl := aq_quad w hk jh ww kh (aq_comm w ij (am_closed w hk rk))
  have kl := am_compose w gk wl gz
  exact ⟨g,z,tg,gz,b,a,am_compose w jh (aq_comm w kh rh) jl,
    aq_comm w (am_compose w hk kh hl) rh,ad_right w (an_group w) add hl kl jl⟩

/-- If gN=mn and the two quadrances clear to m² and n², their
    product is the square of g. Only the common denominator cancels. -/
theorem gap_square (w : rw_marked Q e o f M D P)
    (rN : Aligned Q e N) (live : ¬ SameRow Q N o)
    (gz : am_mul Q e o g N z) (mn : am_mul Q e o m n z)
    (mm : am_mul Q e o m m A) (nn : am_mul Q e o n n B)
    (qa : am_mul Q e o q N A) (pb : am_mul Q e o p N B) :
    ∃ W, am_mul Q e o g g W ∧ am_mul Q e o q p W := by
  obtain ⟨C,zz,_⟩ := am_total w (am_closed w gz rN) z
  obtain ⟨S,ns,_⟩ := am_total w rN N
  obtain ⟨W,gg,_⟩ := am_total w (ad_axis w gz) g
  obtain ⟨V,qp,_⟩ := am_total w (ad_axis w qa) p
  have rs := am_closed w ns rN
  have vc := aq_quad w qa pb qp ns (aq_quad w mn mn mm nn zz)
  have wc := aq_quad w gz gz gg ns zz
  have eq := (am_cancel w (aq_live w ns live live) (aq_comm w vc rs) (aq_comm w wc rs)).mpr am_refl
  exact ⟨W,gg,am_move w qp am_refl am_refl eq⟩


/-- The unnormalized polynomial at the common pole is exactly
    2 n m (J-H), with H and J the normalized energies. -/
def EnergyBisector (Q : X → X → Prop) (e o h n m v p y l : X) : Prop :=
  ∃ i j H J k b Z r, hs_pair Q e o true v p v p i ∧ hs_pair Q e o true y l y l j ∧
    hs_div Q e o i n H ∧ hs_div Q e o j m J ∧ IntrinsicSum Q H k J ∧
    am_mul Q e o n m b ∧ IntrinsicSum Q b b Z ∧ ro_positive Q e o Z ∧
    BisectorValue Q e o true e h y l v p r ∧ am_mul Q e o k Z r ∧
    (ro_real_square Q e o r ↔ ro_real_square Q e o k)

theorem energy_bisector (w : rw_marked Q e o f M D P)
    (em : IntrinsicSum Q e h o) (pn : ro_positive Q e o n) (pm : ro_positive Q e o m)
    (xx : hs_pair Q e o true v p v p i) (yy : hs_pair Q e o true y l y l j)
    (div : hs_div Q e o i n H) (frac : hs_div Q e o j m J)
    (left : hs_read Q e o true v p e h q t) (right : hs_read Q e o true y l e h a s)
    (first : DefectScale Q e o t H) (second : DefectScale Q e o s J) :
    EnergyBisector Q e o h n m v p y l := by
  obtain ⟨W,g,k,hj,tg,gk,hk⟩ := (defect_order w first second).1
  obtain ⟨T,_,_,_,N,pp,yy',xx',tj,ui,_,test⟩ :=
    bisector_gap w (hs_read_swap w right) (hs_read_swap w left) tg
  have rn := am_star_axis w (ro_self w pn.1)
  have rm := am_star_axis w (ro_self w pm.1)
  have hn := (hs_div_exact w rn pn.2).mp div
  have jm := (hs_div_exact w rm pm.2).mp frac
  have rt := hs_axis w pp
  obtain ⟨I,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have pole : hs_pair Q e o true e h e h I :=
    ⟨e,e,e,e,am_star_one,am_one_left,hs_two_negatives w em em (ap_scalar w am_unit),am_refl,ee⟩
  have two := (ag_rows w am_refl am_refl (hs_unique w pole pp)).mp ee
  obtain ⟨b,nm,_⟩ := am_total w rn m
  have pos : ro_positive Q e o b := ⟨ro_product w pn.1 pm.1 nm,aq_live w nm pn.2 pm.2⟩
  obtain ⟨Z,tb,_⟩ := am_total w rt b
  have twice := ad_right w (an_group w) two am_one_left am_one_left tb
  have scale := ro_rise w pos.1 pos twice
  obtain ⟨U,ji,_⟩ := am_total w (hs_axis w yy) i
  have wb := aq_quad w hn jm hj nm (aq_comm w ji (hs_axis w xx))
  have tj' := am_move w tj am_refl (hs_unique w yy' yy) am_refl
  have ui' := am_move w ui am_refl (hs_unique w xx' xx) am_refl
  obtain ⟨_,tu,_⟩ := am_total w rt U
  have tn := am_move w tu am_refl am_refl (am_rev (am_assoc w tj' ji ui' tu))
  obtain ⟨_,wz,_⟩ := am_total w (ad_axis w wb) Z
  have wn := am_move w wz am_refl am_refl (az_actions w (ap_star_add w) tb wz wb tn)
  obtain ⟨r,gr,_⟩ := am_total w (ad_axis w gk) N
  have kr := am_compose w gk wn gr
  exact ⟨i,j,H,J,k,b,Z,r,xx,yy,div,frac,hk,nm,twice,scale,(test r).mpr gr,kr,
    fun pos' => ro_quot w scale.1 pos' scale.2 kr,
    fun pos' => ro_product w pos' scale.1 kr⟩

#print axioms EnergyBisector
#print axioms energy_bisector
#print axioms root_frame
#print axioms gap_minor
#print axioms gap_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
