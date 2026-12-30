import BNSeparate
import BNExclude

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

/-- Compare the two measured distances r and s. The first has
    factor g, the second h and their product gh after removing
    nonzero rational squares. -/
theorem bn_reduce (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hg : ZRational Q e o g) (ng : ¬ SameRow Q g o)
    (hm : ZRational Q e o m) (nm : ¬ SameRow Q m o)
    (mm : am_mul Q e o m m v) (gh : am_mul Q e o g h d)
    (gv : am_mul Q e o g v r) (gd : am_mul Q e o g d s)
    (miss : ¬ BNBase Q e o q g ∧ ¬ BNBase Q e o q h ∧ ¬ BNBase Q e o q d)
    (Wd : IntrinsicSum Q W d o) (anchor : BJPoint Q e o c W o)
    (nW : ¬ SameRow Q W o) (pt : BJPoint Q e o c x U) (other : BJPoint Q e o c y V)
    (xr : IntrinsicSum Q x d r) (ys : IntrinsicSum Q y d s) :
    ¬ BNBase Q e o q r ∧ ¬ BNBase Q e o q s ∧
    (∃ t, am_mul Q e o r s t ∧ ¬ BNBase Q e o q t) ∧ BNSeparate Q e o d c W x U y V := by
  have prime := count_prime_three w two (an_swap w en)
  have rq := zr_whole w (.inl prime.1)
  have law : BNLaw Q e o (BNBase Q e o q) := bn_lift w (bn_square w) rq prime.2.1
  obtain ⟨j,qq,_⟩ := am_total w (zr_axis w rq) q
  have yes : BNBase Q e o q q := .inr ⟨j,qq,q,rq,qq⟩
  obtain ⟨l,gg,_⟩ := am_total w (zr_axis w hg) g
  have hl := zr_mul w hg hg gg
  have hv := zr_mul w hm hm mm
  have nl := aq_live w gg ng ng
  have nv := aq_live w mm nm nm
  have first := law.2 _ _ _ hv nv (law.1 _ ⟨m,hm,mm⟩) (aq_comm w gv (zr_axis w hv))
  have second := law.2 _ _ _ hl nl (law.1 _ ⟨g,hg,gg⟩) (am_compose w gg gh gd)
  obtain ⟨a,vl,_⟩ := am_total w (zr_axis w hv) l
  obtain ⟨b,mg,_⟩ := am_total w (zr_axis w hm) g
  have ha := zr_mul w hv hl vl
  obtain ⟨t,at',_⟩ := am_total w (zr_axis w ha) d
  have prod := law.2 _ _ _ ha (aq_live w vl nv nl)
    (law.1 _ ⟨b,zr_mul w hm hg mg,rr_square_product w mm gg mg vl⟩) at'
  have gr := bhc_assoc w gg gv (aq_comm w vl (zr_axis w hl))
  have rg := aq_comm w gr (am_closed w gv (zr_axis w hv))
  have rs := bhc_assoc w rg gd at'
  have left := fun hit => miss.1 (first.mpr hit)
  have right := fun hit => miss.2.1 (second.mpr hit)
  have both := fun hit => miss.2.2 (prod.mpr hit)
  exact ⟨left,right,⟨t,rs,both⟩,
    bn_separate w two en Wd anchor nW pt other xr ys (aq_live w gv ng nv) rs law yes
      left right both⟩

#print axioms bn_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
