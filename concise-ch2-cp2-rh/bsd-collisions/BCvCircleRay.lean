import BCvCircleBase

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}


/-- On y = s x + t the sum of the squares minus E has coefficients
    1+s², 2st, t²−E. The actual ordinate need only agree at p. -/
theorem bcv_circle_ray (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hit : BCvCircle Q e o E p x y) (yh : BVAt Q e o p y h) (hh : Whole Q e o h)
    (sx : am_mul Q e o s x r) (rt : IntrinsicSum Q r t h)
    (ss : am_mul Q e o s s m) (me : IntrinsicSum Q m e u)
    (sl : IntrinsicSum Q s s l) (lt : am_mul Q e o l t v)
    (tt : am_mul Q e o t t k) (en' : IntrinsicSum Q E n k) :
    BCvRay Q e o p u v n x := by
  obtain ⟨a,b,c,xx,yy,ab,z,ez,nz⟩ := hit
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rx := ad_axis w xx
  have rs := ad_axis w ss
  have rt' := ad_axis w tt
  have rh := am_star_axis w (whole_real w hh)
  obtain ⟨D₁,th⟩ := plus t h
  obtain ⟨T₁,two⟩ := plus t t
  have rT := az_rotate w rt two (an_swap w th)
  obtain ⟨I₁,st,_⟩ := am_total w rs t
  obtain ⟨V₁,sT,_⟩ := am_total w rs T₁
  have eq := grp.single (ag_distrib w two st st sT) (ad_right w grp sl st st lt)
  obtain ⟨M₁,mx,_⟩ := am_total w (am_closed w ss rs) x
  obtain ⟨P₁,sD,_⟩ := am_total w rs D₁
  have mp := ag_distrib w rT (bhc_assoc w ss sx mx) (am_move w sT am_refl am_refl eq) sD
  obtain ⟨j,ux,_⟩ := am_total w (an_sum_axis w (am_closed w ss rs) am_unit me) x
  obtain ⟨q,jv⟩ := plus j v
  have xP := az_rotate w (an_swap w (ad_right w grp me mx am_one_left ux)) mp jv
  have rq := an_sum_axis w (am_closed w ux rx) (am_closed w lt rt') jv
  obtain ⟨J₁,qx,_⟩ := am_total w rq x
  obtain ⟨L₁,xP',_⟩ := am_total w rx P₁
  have rD := am_compose w (aq_comm w sx rx) sD xP'
  obtain ⟨H₁,hsq,_⟩ := am_total w rh h
  have kL := bp_square_gap w tt hsq th (an_swap w rt) rD
  obtain ⟨Z₁,Jk⟩ := plus J₁ k
  have aH := az_rotate w (ag_distrib w xP xx xP' (aq_comm w qx rx)) (an_swap w kL) Jk
  obtain ⟨W₁,Jn⟩ := plus J₁ n
  have EW := az_rotate w en' (an_swap w Jn) (an_swap w Jk)
  have bH := bv_mul w hp hh hh yh yh yy hsq
  obtain ⟨g,Zg,ng⟩ := bv_add w hp (bv_equal w hp am_refl) bH ab aH
  exact ⟨j,q,J₁,W₁,ux,jv,qx,Jn,bv_null_diff w hp ng nz (az_difference w Zg ez EW)⟩

/-- At odd p a vanishing middle coefficient forces s or t to
    vanish. The former leaves the unit in the leading coefficient,
    the latter would force E itself to vanish. -/
theorem bcv_circle_live (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ne : ¬ BVNull Q e o p E) (two : IntrinsicSum Q e e a) (odd : ¬ CountDvd Q e o p a)
    (hs : rc_count Q e o s) (ht : Whole Q e o t)
    (ss : am_mul Q e o s s m) (me : IntrinsicSum Q m e u)
    (sl : IntrinsicSum Q s s l) (lt : am_mul Q e o l t v)
    (tt : am_mul Q e o t t k) (en' : IntrinsicSum Q E n k)
    (all : BVNull Q e o p u ∧ BVNull Q e o p v ∧ BVNull Q e o p n) : False := by
  have ha := rc_succ (count_one w) two
  have hl := count_add w hs hs sl
  rcases bcv_null_factors w hp (.inl hl) ht lt all.2.1 with nl|nt
  · have ns := (bcv_null_factors w hp (.inl ha) (.inl hs) ((ri_double w two).mpr sl) nl).resolve_left
      (fun na => odd (bp_even_count w hp ha ((bcv_null w hp (.inl ha)).mp na)))
    have no := bv_null_diff w hp (bv_null_mul w hp ns ns ss) all.1 me
    exact bp_odd_one w hp ((bcv_null w hp (.inl (count_one w))).mp no)
  exact ne (bv_null_diff w hp all.2.2 (bv_null_mul w hp nt nt tt) (an_swap w en'))

#print axioms bcv_circle_ray
#print axioms bcv_circle_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
