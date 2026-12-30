import BViReturn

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

/-- A signed count of magnitude strictly below p can vanish modulo p
    only at zero. Both signs give divisibility of the same magnitude. -/
theorem bgd_blank (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (box : Box Q e o u b) (small : Smaller Q e o b p)
    (null : BVNull Q e o p u) : SameRow Q u o := by
  obtain ⟨a,ha,ab,sign⟩ := box
  have na : BVNull Q e o p a := by
    rcases sign with ua|au
    · exact bv_blank w ⟨u,an_swap w ((rc_add_zero w am_refl).mpr ua),null⟩
    exact bv_null_diff w hp null (bv_blank w (bv_equal w hp am_refl)) (an_swap w au)
  have pa := bp_even_count w hp ha ((bcv_null w hp (.inl ha)).mp na)
  have ao := (hs_row_cases w a o).resolve_right (fun live =>
    read_no_back w small (within_trans w (divisor_within w hp.1 live pa) ab))
  rcases sign with ua|au
  · exact am_trans ua ao
  exact (rc_add_zero w ao).mp (an_swap w au)

/-- A hit at the cell of x and y forces their actual cubic difference
    to vanish modulo the same prime, before any clearing is chosen. -/
theorem bgd_hit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (cell : BVCell Q e o p x y t) (hit : BUHit Q e o A B p t)
    (err : BUError Q e o A B x y z) : BVNull Q e o p z := by
  obtain ⟨a,b,atT,_,_,xa,yb⟩ := cell
  obtain ⟨_,_,div⟩ := id atT
  have ha : Whole Q e o a := .inl div.2.1
  have hb : Whole Q e o b := .inl div.1
  obtain ⟨d,hd,localErr⟩ := bu_error w hA hB ha hb
  obtain ⟨q,dd,_⟩ := am_total w (am_star_axis w (whole_real w hd)) d
  have pq := (bu_cell w hA hB hp atT).mp hit d e d q localErr (count_one w)
    (fun pe => bsp_avoid_unit w e p hp pe pe) hd am_one_left dd
  have nd := (bcv_null w hp hd).mpr
    ((bp_even_product w hp hd hd dd (bhc_signed pq)).elim (fun h => h) (fun h => h))
  obtain ⟨r,s,l,u,v,⟨j,xx,xj⟩,Ax,rs,lB,yy,vz⟩ := err
  obtain ⟨c,h,i,g,k,⟨m,aa,am⟩,Aa,ch,iB,bb,kd⟩ := localErr
  have jm := bv_mul w hp ha ha xa xa xx aa
  have rc := bv_mul w hp ha (whole_mul w ha ha aa) xa jm xj am
  have sh := bv_mul w hp hA ha (bv_equal w hp am_refl) xa Ax Aa
  have li := bv_add w hp rc sh rs ch
  have ug := bv_add w hp li (bv_equal w hp am_refl) lB iB
  have vk := bv_mul w hp hb hb yb yb yy bb
  obtain ⟨a',da,na⟩ := bv_diff w hp vk ug vz kd
  exact bv_null_add w hp nd na da

/-- One prime suffices when the cleared error fits strictly below it.
    The clearing count need only be nonzero. -/
theorem bgd_lift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (cell : BVCell Q e o p x y t) (hit : BUHit Q e o A B p t)
    (err : BUError Q e o A B x y z) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dz : am_mul Q e o d z u) (box : Box Q e o u b) (small : Smaller Q e o b p) :
    SameRow Q z o := by
  have null := bv_null_scale w (.inl hd) (bgd_hit w hA hB hp cell hit err) dz
  exact ((am_zero w dz).mp (bgd_blank w hp box small null)).resolve_left nd

#print axioms bgd_blank
#print axioms bgd_hit
#print axioms bgd_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
