import BWCount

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

/-- At the unscaled modulus two the four cells all contribute.
    The resulting count differs from the original one. -/
theorem bw_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o) :
    ∃ b, IntrinsicSum Q j e b ∧ BWCount Q e o n d j k E F b ∧ ¬ SameRow Q b q := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ho : rc_count Q e o o := rc_null am_refl
  have one := count_one w
  have hn := rc_succ one two
  have ne := an_swap w en
  have qe := (rc_add_step w two ne).mp ((ri_double w two).mp nn)
  have on' : Smaller Q e o o n := ⟨n,hn,ri_two_live w two,(zero n).1⟩
  have en' : Smaller Q e o e n := ⟨e,one,am_one_live w,two⟩
  have z := am_zero_right w (cd_axis w hn)
  have u := am_one_right w (cd_axis w hn)
  have hit : ∀ t x y, BQCell Q e o n t x y → BWHit Q e o n d j k E F t := by
    intro t x y cell
    obtain ⟨_,_,div⟩ := id cell
    obtain ⟨R,xr⟩ := plus x d
    obtain ⟨T,jr,_⟩ := am_total w (ad_axis w jn) R
    obtain ⟨U,ky,_⟩ := am_total w (am_closed w jn (ad_axis w nn)) y
    exact ⟨x,y,R,T,U,cell,xr,jr,ky,bw_blank w two en nn jn hd cube qd Ad aa he jf div.2.1 div.1 xr jr ky⟩
  have h1 := hit e o o ⟨o,(zero e).1,ho,ho,on',o,z,(zero o).1⟩
  have h2 := hit n e o ⟨e,two,ho,one,en',o,z,(zero e).1⟩
  have h3 := hit q o e ⟨n,ne,one,ho,on',n,u,(zero n).2⟩
  have h4 := hit j e e ⟨q,qe,one,one,en',n,u,ne⟩
  have start : CountRead Q e o (BWHit Q e o n d j k E F) o o o :=
    count_read_start am_refl am_refl am_refl
  have first := count_read_next ho start (zero e).1 (.inl ⟨h1,(zero e).1,(zero e).1⟩)
  have second := count_read_next one first two (.inl ⟨h2,two,en⟩)
  obtain ⟨l,qq⟩ := plus q q
  obtain ⟨s,lj⟩ := plus l j
  have third := count_read_next hn second ne (.inl ⟨h3,ne,qq⟩)
  have last := count_read_next (rc_succ hn ne) third qe (.inl ⟨h4,qe,lj⟩)
  obtain ⟨b,je⟩ := plus j e
  refine ⟨b,je,⟨j,j,s,nn,last,je⟩,?_⟩
  intro bq
  have jn' := rc_injective w je ne bq
  have q1 := rc_injective w qe two jn'
  exact ri_two_live w two (rc_injective w ne (zero e).1 q1)

#print axioms bw_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
