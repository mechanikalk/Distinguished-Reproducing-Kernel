import BWBase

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Can this point actually be observed by a companion chord? -/
def BWFrom (Q : X → X → Prop) (e o d j k A J x y : X) : Prop :=
  ∃ R T U, IntrinsicSum Q x d R ∧ am_mul Q e o j R T ∧ am_mul Q e o k y U ∧
    BWImage Q e o A J T U

theorem bw_from (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : ZRational Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (pt : BJPoint Q e o c x y) (xr : IntrinsicSum Q x d R) (nr : ¬ SameRow Q R o) :
    BWFrom Q e o d j k A J x y ↔ BPSquare Q e o R := by
  constructor
  · rintro ⟨r,T,U,xt,jt,ky,image⟩
    have jr := am_move w jt am_refl ((an_group w).single xt xr) am_refl
    exact ((bw_reverse w two en nn jn hd cube qd Ad aa he jf hJ nJ xr nr jr ky).mp image).2
  intro sq
  obtain ⟨T,jr,_⟩ := am_total w (ad_axis w jn) R
  obtain ⟨U,ky,_⟩ := am_total w (am_closed w jn (ad_axis w nn)) y
  exact ⟨R,T,U,xr,jr,ky,(bw_reverse w two en nn jn hd cube qd Ad aa he jf hJ nJ xr nr jr ky).mpr ⟨pt,sq⟩⟩

theorem bw_left (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : ZRational Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (pt : BJPoint Q e o c x y) (xr : IntrinsicSum Q x d R)
    (other : BJPoint Q e o c z Y) (zs : IntrinsicSum Q z d S)
    (rs : am_mul Q e o R S J) :
    BNBase Q e o q R ↔ BWFrom Q e o d j k A J x y ∨ BWFrom Q e o d j k A J z Y := by
  have prime := count_prime_three w two (an_swap w en)
  have nr := fun ro => nJ ((am_zero w rs).mpr (.inl ro))
  have ns := fun so => nJ ((am_zero w rs).mpr (.inr so))
  have first := bw_from w two en nn jn hd cube qd Ad aa he jf hJ nJ pt xr nr
  have second := bw_from w two en nn jn hd cube qd Ad aa he jf hJ nJ other zs ns
  have test := bw_base w (zr_whole w (.inl prime.1)) prime.2.1 hd qd Ad rs nr
    (zr_add w other.1 hd zs) ns
  exact test.trans ⟨fun h => h.elim (fun a => .inl (first.mpr a)) (fun a => .inr (second.mpr a)),
    fun h => h.elim (fun a => .inl (first.mp a)) (fun a => .inr (second.mp a))⟩

theorem bw_right (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hd : ZRational Q e o d) (qa : IntrinsicSum Q q a o)
    (law : BZLaw Q e o n q d c u A J) (chord : BWChord Q e o A J V B Z Y m T U) :
    BNBase Q e o a V ↔ BZPair Q e o n c u V B ∨ BZPair Q e o n c u Z Y := by
  have prime := count_prime_three w two (an_swap w en)
  have ha := zr_neg w (zr_whole w (.inl prime.1)) qa
  have na := fun ao => prime.2.1 ((rc_add_zero w ao).mp qa)
  obtain ⟨G,ad,gd⟩ := bw_opposite w qa qd Ad jf hd
  have prod := (bw_observe w two en qd Ad aa he jf chord).1
  obtain ⟨first,second,nv,nz,_⟩ := chord
  have test := bw_base w ha na hd ad gd prod nv second.1 nz
  have left := law.1 V B
  have right := law.1 Z Y
  refine test.trans ⟨?_,?_⟩
  · rintro (hv|hz)
    · exact .inl (left.mpr ⟨nv,first,hv⟩)
    exact .inr (right.mpr ⟨nz,second,hz⟩)
  rintro (hv|hz)
  · exact .inl (left.mp hv).2.2
  exact .inr (right.mp hz).2.2

#print axioms BWFrom
#print axioms bw_from
#print axioms bw_left
#print axioms bw_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
