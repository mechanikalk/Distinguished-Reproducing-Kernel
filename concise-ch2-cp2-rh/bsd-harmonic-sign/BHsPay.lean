import BCeReturn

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
variable {X₁ f₁ : X}

/-- Double the scale before squaring, then double the square. -/
theorem bhs_eight (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d p)
    (eight : am_mul Q e o d p q) (sx : am_mul Q e o s x i)
    (ii : am_mul Q e o i i m) (ss : IntrinsicSum Q s s t)
    (tx : am_mul Q e o t x j) (jj : am_mul Q e o j j z)
    (JN : IntrinsicSum Q z z N) : am_mul Q e o q m N := by
  have di := bhc_assoc w ((ri_double w two).mpr ss) sx tx
  exact am_compose w eight (aq_quad w di di four ii jj) ((ri_double w two).mpr JN)

/-- The inequalities v ≤ b u and n ≤ 8 m put v s n below
    (8 b s) (m u). Cancel the same positive factor 8 b s on the
    signed reading after using m u ≤ a. -/
theorem bhs_pay (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hb : rc_count Q e o b)
    (hg : rc_count Q e o g) (hm : rc_count Q e o m)
    (hu : rc_count Q e o u) (ha : rc_count Q e o a)
    (hk : rc_count Q e o k)
    (hw : Whole Q e o X₁)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d p)
    (eight : am_mul Q e o d p q) (bg : am_mul Q e o b s g)
    (qg : am_mul Q e o q g c) (nc : ¬ SameRow Q c o)
    (ck : am_mul Q e o c k f₁) (mu : am_mul Q e o m u r)
    (ra : Within Q e o r a) (bu : am_mul Q e o b u t)
    (vt : Within Q e o v t) (hv : rc_count Q e o v)
    (qm : am_mul Q e o q m N) (nN : Within Q e o n N)
    (vs : am_mul Q e o v s i) (in' : am_mul Q e o i n j)
    (kx : am_mul Q e o k X₁ x) (fx : am_mul Q e o f₁ X₁ y)
    (box : Box Q e o y j) : Box Q e o x a := by
  have hd := rc_succ (count_one w) two
  have hq := count_mul w hd (count_mul w hd hd four) eight
  have hc := count_mul w hq hg qg
  obtain ⟨V,hV,st⟩ := cd_mul w hs (count_mul w hb hu bu)
  have gu := am_compose w (aq_comm w bg (cd_axis w hs)) bu st
  have iV := be_mono w hs vt (aq_comm w vs (cd_axis w hs)) st
  have hi := count_mul w hv hs vs
  have hN := count_mul w hq hm qm
  obtain ⟨W,_,iN⟩ := cd_mul w hi hN
  obtain ⟨P,_,VN⟩ := cd_mul w hV hN
  have jW := be_mono w hi nN in' iN
  have axN := cd_axis w hN
  have WP := be_mono w hN iV (aq_comm w iN axN) (aq_comm w VN axN)
  have cr := aq_quad w gu qm (aq_comm w qg (cd_axis w hg)) (aq_comm w mu (cd_axis w hu)) VN
  obtain ⟨A,_,ca⟩ := cd_mul w hc ha
  have jA := within_trans w jW (within_trans w WP (be_mono w hc ra cr ca))
  exact be_drop w hc nc ha (whole_mul w (.inl hk) hw kx) (bhc_assoc w ck kx fx) ca
    (be_extent w jA box)

#print axioms bhs_eight
#print axioms bhs_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
