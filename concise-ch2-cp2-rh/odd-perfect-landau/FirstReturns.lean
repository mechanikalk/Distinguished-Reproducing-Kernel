import TwoFaces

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

/-- Send the unit to the point one turn off x. Follow the inverse
    partner from the unit, then apply the original motion. Retain
    every name of the resulting row. -/
def OPColumnReturn (Q : X → X → Prop) (e i x n : X) : Prop :=
  ∃ A B z t v, IntrinsicSum Q x i z ∧ pmv_pair Q A B ∧ A e z ∧ B t e ∧
    A t v ∧ SameRow Q v n

/-- The point and both motions exist. All choices return exactly
    the same row. No primality hypothesis enters this comparison. -/
theorem op_column_return (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    ∀ p, OPColumnReturn Q e i x p ↔ SameRow Q n p := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have norm : ∀ z, IntrinsicSum Q x i z → NormAt Q e o z n :=
    fun _ xi => (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  intro p
  constructor
  · rintro ⟨A,B,z,t,v,xi,pair,ez,te,tv,vp⟩
    have zn : NormAt Q e o z v :=
      ⟨t,.inr ⟨A,B,pair,ez,te⟩,am_of (am_exact w pair) ez tv⟩
    exact am_trans (norm_unique w (norm z xi) zn) vp
  intro np
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  have zn := norm z xi
  have nz : ¬ SameRow Q z o := fun zo =>
    roc_live w (count_mul w hx hx xx) ae ((norm_zero w zn).mpr zo)
  obtain ⟨t,zt,_⟩ := id zn
  obtain ⟨A,B,pair,ez,te⟩ := zt.resolve_left (fun both => nz both.1)
  obtain ⟨v,tv⟩ := pair.1.1 t
  have zv : NormAt Q e o z v :=
    ⟨t,.inr ⟨A,B,pair,ez,te⟩,am_of (am_exact w pair) ez tv⟩
  exact ⟨A,B,z,t,v,xi,pair,ez,te,tv,am_trans (norm_unique w zv zn) np⟩

theorem op_column_exists (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) :
    ∃ n, OPColumnReturn Q e i x n ∧ ∀ p, OPColumnReturn Q e i x p → SameRow Q n p := by
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have exactAt := op_column_return w hi hx xx ae
  exact ⟨n,(exactAt n).mpr am_refl,fun p => (exactAt p).mp⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- An immediate image with unit mark p is encountered for the
    first time on the even inputs. One motion must account for
    the present hit and for all earlier exclusions. -/
def OPFirstRow (Q : X → X → Prop) (e o i x p : X) : Prop :=
  ∃ A B, pmv_pair Q A B ∧ A e p ∧
    ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
    (∃ n, OPColumnReturn Q e i x n ∧ RowMoved Q (rc_count Q e o) A n) ∧
    ∀ y s, rc_count Q e o y → CountEven Q e o y → Smaller Q e o y x →
      OPColumnReturn Q e i y s → ¬ RowMoved Q (rc_count Q e o) A s

/-- Identify the first encounter after it has been specified by
    the two motions. -/
theorem op_first_row_test (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    OPFirstRow Q e o i x p ↔ CountPrime Q e o p ∧ Smaller Q e o x p ∧ CountDvd Q e o p n := by
  have ret := op_column_return w hi hx xx ae
  constructor
  · rintro ⟨A,B,pair,ep,imm,⟨b,hit,ab⟩,miss⟩
    have hp := (count_prime_motion w).mpr ⟨A,B,pair,ep,imm⟩
    have pn := cd_move w ((count_image_action w pair ep b).mp ab) am_refl
      (am_rev ((ret b).mp hit))
    refine ⟨hp,(op_bound w hp.1 hx).resolve_left ?_,pn⟩
    intro px
    obtain ⟨y,c,s,hy,⟨k,hk,dk⟩,yx,yy,ce,ps⟩ := (op_earlier w two hx dx xx ae hp pn).mp px
    exact miss y s hy ⟨k,hk,(ri_double w two).mp dk⟩ yx
      ((op_column_return w hi hy yy ce s).mpr am_refl) ((count_image_action w pair ep s).mpr ps)
  rintro ⟨hp,xp,pn⟩
  obtain ⟨A,B,pair,ep,imm⟩ := (count_prime_motion w).mp hp
  refine ⟨A,B,pair,ep,imm,⟨n,(ret n).mpr am_refl,(count_image_action w pair ep n).mpr pn⟩,?_⟩
  rintro y b hy ⟨k,hk,kk⟩ yx hit ab
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have sb := (op_column_return w hi hy yy ce b).mp hit
  have ps := cd_move w ((count_image_action w pair ep b).mp ab) am_refl (am_rev sb)
  exact read_no_back w xp ((op_earlier w two hx dx xx ae hp pn).mpr
    ⟨y,c,s,hy,⟨k,hk,(ri_double w two).mpr kk⟩,yx,yy,ce,ps⟩)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The first mark is unique, even when the two tests use
    different turns and different motion representatives. -/
theorem op_first_row_unique (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hj : Turn Q e o j) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (even : CountEven Q e o x) (left : OPFirstRow Q e o i x p)
    (right : OPFirstRow Q e o j x q) : SameRow Q p q := by
  obtain ⟨k,hk,kk⟩ := even
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have dx : CountDvd Q e o d x := ⟨k,hk,(ri_double w two).mpr kk⟩
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨hp,xp,r,hr,pr⟩ := (op_first_row_test w hi two hx dx xx ae).mp left
  obtain ⟨hq,xq,qn⟩ := (op_first_row_test w hj two hx dx xx ae).mp right
  exact am_rev ((op_large w hx nx xx ae hp xp hr pr).2.2.1 q hq xq qn)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Equality of the mark and the returned row is the exact missing
    condition. The image comparison uses no factorization. -/
theorem op_first_row_whole (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (first : OPFirstRow Q e o i x p) : OPColumnReturn Q e i x p ↔ CountCover Q e o n := by
  obtain ⟨A,B,pair,ep,imm,⟨b,hit,ab⟩,_⟩ := first
  have hp : rc_count Q e o p := imm.1 ⟨p,⟨e,count_one w,ep⟩,am_refl⟩
  have hn := rc_succ (count_mul w hx hx xx) ae
  have cover := (count_action_cover w pair ep).mpr imm
  have ret := op_column_return w hi hx xx ae
  have pn := cd_move w ((count_image_action w pair ep b).mp ab) am_refl
    (am_rev ((ret b).mp hit))
  have sub := (count_image_order w hn).mp pn
  constructor
  · intro eq
    have np := (count_image_order w hp).mp (cd_move w (cd_self w hn) am_refl ((ret p).mp eq))
    refine ⟨count_image_inside w hn,fun full => cover.2.1 (fun {_} h => sub (full h)),?_⟩
    intro c hc gap
    rcases cover.2.2 c hc (fun {_} h => gap (np h)) with back|full
    · exact .inl (fun {_} h => np (back h))
    exact .inr full
  intro immediate
  rcases immediate.2.2 p hp sub with back|full
  · exact (ret p).mpr (cd_antisymm w ((count_image_order w hp).mpr back) pn)
  exact (cover.2.1 full).elim

/-- Read the very same equality by the two original faces. -/
theorem op_first_row_faces (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (even : CountEven Q e o x)
    (xi : IntrinsicSum Q x i z) (zt : am_star Q e o z t) (first : OPFirstRow Q e o i x p) :
    OPColumnReturn Q e i x p ↔ OPTwoFaces Q e o i z t := by
  obtain ⟨k,hk,kk⟩ := even
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  exact (op_first_row_whole w hi hx xx ae first).trans
    (op_face_only w hi two hx nx xx ae ⟨k,hk,(ri_double w two).mpr kk⟩ xi zt).2

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Above any bound the same input and the same new mark work
    simultaneously for every turn. -/
theorem op_first_row_far (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
      rc_count Q e o p ∧ Smaller Q e o x p ∧ ∀ i, Turn Q e o i → OPFirstRow Q e o i x p := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨x,a,n,p,q,hx,mx,dx,xx,ae,hp,xp,hq,pq,_⟩ := op_far w two hm
  obtain ⟨k,hk,dk⟩ := id dx
  exact ⟨x,p,hx,mx,⟨k,hk,(ri_double w two).mp dk⟩,hp.1,xp,
    fun _ hi => (op_first_row_test w hi two hx dx xx ae).mpr ⟨hp,xp,q,hq,pq⟩⟩

/-- The mark can be new without being the whole return, even for
    arbitrarily late inputs and with agreement across all turns. -/
theorem op_first_row_split (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧ CountEven Q e o x ∧
      rc_count Q e o p ∧ Smaller Q e o x p ∧
      ∀ i, Turn Q e o i → OPFirstRow Q e o i x p ∧ ¬ OPColumnReturn Q e i x p := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,four⟩ := plus t e
  obtain ⟨g,five⟩ := plus l e
  obtain ⟨x,a,n,p,q,hx,mx,dx,xx,ae,hp,xp,pl,hq,pq,qx,test⟩ := op_five_far w two three four five hm
  obtain ⟨k,hk,dk⟩ := id dx
  have ne : ¬ SameRow Q q e := by
    obtain ⟨v,ten⟩ := plus g g
    exact (op_five_gap w two three four five ten hx dx xx ae hp xp pl hq pq qx).1
  refine ⟨x,p,hx,mx,⟨k,hk,(ri_double w two).mp dk⟩,hp.1,xp,?_⟩
  intro i hi
  have first := (op_first_row_test w hi two hx dx xx ae).mpr ⟨hp,xp,q,hq,pq⟩
  have hc := count_mul w hx hx xx
  exact ⟨first,fun hit => ne (test.mp ((count_image_prime w (rc_succ hc ae)
    (roc_live w hc ae)).mpr ((op_first_row_whole w hi hx xx ae first).mp hit)))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Identification. First meeting a new immediate image and
    returning its own mark must happen at the same input.
    Neither side of this equivalence is assumed. -/
theorem op_first_row_return (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∀ m, rc_count Q e o m → ∃ x p, rc_count Q e o x ∧ Smaller Q e o m x ∧
      CountEven Q e o x ∧ ∀ j, Turn Q e o j → OPFirstRow Q e o j x p ∧ OPColumnReturn Q e j x p) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) := by
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro many m hm
    obtain ⟨x,p,hx,mx,_,all⟩ := many m hm
    obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
    obtain ⟨n,ae⟩ := plus a e
    obtain ⟨first,hit⟩ := all i hi
    exact ⟨x,a,n,hx,mx,xx,ae,(count_image_prime w (rc_succ ha ae) (roc_live w ha ae)).mpr
      ((op_first_row_whole w hi hx xx ae first).mp hit)⟩
  intro many m hm
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨l,me⟩ := plus m e
  obtain ⟨x,a,n,hx,lx,xx,ae,hn⟩ := many l (rc_succ hm me)
  have mx := read_smaller_back w me lx
  have dx := (cd_decide w (rc_succ (count_one w) two) hx).resolve_right
    (fun ox => read_no_back w lx ⟨m,hm,(ag_rows w
      (am_rev ((op_square_odd w two hx ox xx ae).2.mp hn)) am_refl am_refl).mp (an_swap w me)⟩)
  obtain ⟨k,hk,dk⟩ := id dx
  have xn := pairing_below w ae (count_square_bound w hx xx)
  exact ⟨x,n,hx,mx,⟨k,hk,(ri_double w two).mp dk⟩,fun _ hj =>
    ⟨(op_first_row_test w hj two hx dx xx ae).mpr ⟨hn,xn,cd_self w hn.1⟩,
      (op_column_return w hj hx xx ae n).mpr am_refl⟩⟩

end

#print axioms OPColumnReturn
#print axioms op_column_return
#print axioms op_column_exists
#print axioms OPFirstRow
#print axioms op_first_row_test
#print axioms op_first_row_unique
#print axioms op_first_row_whole
#print axioms op_first_row_faces
#print axioms op_first_row_far
#print axioms op_first_row_split
#print axioms op_first_row_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
