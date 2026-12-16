import SignedScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- Three scalar rows, compared coordinate by coordinate. -/
def hp_axes (Q : X → X → Prop) (e : X) (A : X × X × X) :=
  Aligned Q e A.1 ∧ Aligned Q e A.2.1 ∧ Aligned Q e A.2.2

def hp_same (Q : X → X → Prop) (A B : X × X × X) :=
  SameRow Q A.1 B.1 ∧ SameRow Q A.2.1 B.2.1 ∧ SameRow Q A.2.2 B.2.2

/-- The last two coordinates are the coefficients of e and f. -/
def hp_coords (Q : X → X → Prop) (e o f : X) (A : X × X × X) (x : X) :=
  hp_axes Q e A ∧ ∃ z, am_mul Q e o A.2.2 f z ∧ IntrinsicSum Q A.2.1 z x

theorem hp_coords_total (w : rw_marked Q e o f M D P) (h : hp_axes Q e A) :
    ∃ x, hp_coords Q e o f A x := by
  obtain ⟨z,bf,_⟩ := am_total w h.2.2 f
  obtain ⟨x,sum⟩ := (an_group w).reversible.toProbeSum.total A.2.1 z
  exact ⟨x,h,z,bf,sum⟩

theorem hp_resolve (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (x : X) :
    ∃ b c, hp_coords Q e o f (a,b,c) x := by
  obtain ⟨b,c,z,rb,rc,cf,sum⟩ := av_coordinates w x
  exact ⟨b,c,⟨ra,rb,rc⟩,z,cf,sum⟩

/-- r = a*y - b*x. -/
def hp_minor (Q : X → X → Prop) (e o a b x y r : X) :=
  ∃ p q, am_mul Q e o a y p ∧ am_mul Q e o b x q ∧ IntrinsicSum Q q r p

def hp_wedge (Q : X → X → Prop) (e o : X) (A B C : X × X × X) :=
  hp_minor Q e o A.2.1 A.2.2 B.2.1 B.2.2 C.1 ∧
  hp_minor Q e o A.2.2 A.1 B.2.2 B.1 C.2.1 ∧
  hp_minor Q e o A.1 A.2.1 B.1 B.2.1 C.2.2

theorem hp_minor_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (x y : X) :
    ∃ r, hp_minor Q e o a b x y r := by
  obtain ⟨p,ay,_⟩ := am_total w ra y
  obtain ⟨q,bx,_⟩ := am_total w rb x
  obtain ⟨r,sum⟩ := (an_group w).reversible.onto q p
  exact ⟨r,p,q,ay,bx,sum⟩

theorem hp_minor_axis (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ry : Aligned Q e y)
    (h : hp_minor Q e o a b x y r) : Aligned Q e r := by
  obtain ⟨_,_,ay,bx,sum⟩ := h
  exact az_diff_axis w (am_closed w bx rx) (am_closed w ay ry) sum

theorem hp_minor_unique (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o a b x y s) : SameRow Q r s := by
  obtain ⟨_,_,ay,bx,sum⟩ := h
  obtain ⟨_,_,ay',bx',sum'⟩ := g
  exact (an_group w).cancel ((ag_rows w (am_congr w bx bx' am_refl am_refl)
    am_refl am_refl).mp sum) sum' (am_congr w ay ay' am_refl am_refl)

theorem hp_total (w : rw_marked Q e o f M D P) (h : hp_axes Q e A) (B : X × X × X) :
    ∃ C, hp_wedge Q e o A B C := by
  obtain ⟨i,u⟩ := hp_minor_total w h.2.1 h.2.2 B.2.1 B.2.2
  obtain ⟨j,v⟩ := hp_minor_total w h.2.2 h.1 B.2.2 B.1
  obtain ⟨k,t⟩ := hp_minor_total w h.1 h.2.1 B.1 B.2.1
  exact ⟨(i,j,k),u,v,t⟩

theorem hp_wedge_axes (w : rw_marked Q e o f M D P) (b' : hp_axes Q e B)
    (h : hp_wedge Q e o A B C) : hp_axes Q e C :=
  ⟨hp_minor_axis w b'.2.1 b'.2.2 h.1,hp_minor_axis w b'.2.2 b'.1 h.2.1,
   hp_minor_axis w b'.1 b'.2.1 h.2.2⟩

theorem hp_wedge_unique (w : rw_marked Q e o f M D P)
    (h : hp_wedge Q e o A B C) (g : hp_wedge Q e o A B T) : hp_same Q C T :=
  ⟨hp_minor_unique w h.1 g.1,hp_minor_unique w h.2.1 g.2.1,hp_minor_unique w h.2.2 g.2.2⟩

/-- Conjugate the three minors and apply the sign on the last two entries. -/
def hp_correct (Q : X → X → Prop) (e o : X) (sign : Bool) (C T : X × X × X) :=
  ∃ i j, am_star Q e o C.1 T.1 ∧ am_star Q e o C.2.1 i ∧ am_star Q e o C.2.2 j ∧
    hs_sign Q o sign i T.2.1 ∧ hs_sign Q o sign j T.2.2

theorem hp_correct_total (w : rw_marked Q e o f M D P) (sign : Bool) (h : hp_axes Q e C) :
    ∃ T, hp_correct Q e o sign C T ∧ hp_axes Q e T := by
  obtain ⟨a,ra,ca,_⟩ := am_star_total w h.1
  obtain ⟨i,ri,di,_⟩ := am_star_total w h.2.1
  obtain ⟨j,rj,ej,_⟩ := am_star_total w h.2.2
  obtain ⟨b,ib⟩ := hs_sign_total w sign i
  obtain ⟨c,jc⟩ := hs_sign_total w sign j
  exact ⟨(a,b,c),⟨i,j,ca,di,ej,ib,jc⟩,ra,hs_sign_axis w ri ib,hs_sign_axis w rj jc⟩

theorem hp_pole_unique (w : rw_marked Q e o f M D P)
    (h : hp_wedge Q e o A B C) (g : hp_wedge Q e o A B T)
    {V : X × X × X} (j' : hp_correct Q e o sign C U) (k' : hp_correct Q e o sign T V) :
    hp_same Q U V := by
  have eq := hp_wedge_unique w h g
  obtain ⟨_,_,s,t,u',v',z'⟩ := j'
  obtain ⟨_,_,p',q',r',a',b'⟩ := k'
  exact ⟨am_star_congr w s p' eq.1,
    hs_sign_unique w v' a' (am_star_congr w t q' eq.2.1),
    hs_sign_unique w z' b' (am_star_congr w u' r' eq.2.2)⟩

theorem hp_zero (w : rw_marked Q e o f M D P) (h : hp_correct Q e o sign C T) :
    hp_same Q T (o,o,o) ↔ hp_same Q C (o,o,o) := by
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := h
  have l := aq_star_zero w ca
  have m' := (hs_sign_zero w ib).trans (aq_star_zero w di)
  have r' := (hs_sign_zero w jc).trans (aq_star_zero w ej)
  exact ⟨fun z => ⟨l.mp z.1,m'.mp z.2.1,r'.mp z.2.2⟩,
    fun z => ⟨l.mpr z.1,m'.mpr z.2.1,r'.mpr z.2.2⟩⟩

#print axioms hp_axes
#print axioms hp_same
#print axioms hp_coords
#print axioms hp_coords_total
#print axioms hp_resolve
#print axioms hp_minor
#print axioms hp_wedge
#print axioms hp_minor_total
#print axioms hp_minor_axis
#print axioms hp_minor_unique
#print axioms hp_total
#print axioms hp_wedge_axes
#print axioms hp_wedge_unique
#print axioms hp_correct
#print axioms hp_correct_total
#print axioms hp_pole_unique
#print axioms hp_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
