import BPoReturn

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

/-- Write s for the inverse of two, x = s² and t = l + s.
    Then t² = l(l + 1) + x. -/
theorem bmk_square (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (ss : IntrinsicSum Q s s e)
    (ls : IntrinsicSum Q l s t) (le : IntrinsicSum Q l e v)
    (xx : am_mul Q e o s s x) (lv : am_mul Q e o l v d)
    (tt : am_mul Q e o t t u) : IntrinsicSum Q d x u := by
  obtain ⟨a,lt,_⟩ := am_total w (cd_axis w hl) t
  obtain ⟨b,lh,_⟩ := am_total w (cd_axis w hl) s
  obtain ⟨c,st,_⟩ := am_total w (ad_axis w xx) t
  have ts := defect_assoc w ls ss le
  have ab := ag_distrib w ts lt lh lv
  have bx := ag_distrib w ls (aq_comm w lh (ad_axis w xx)) xx st
  exact defect_assoc w ab bx (ad_right w (an_group w) ls lt st tt)

/-- The equation has linear coefficient k(4k + 1). Read the point
    at x = 1/4 and y = (4k + 1/2)x. Twice the abscissa still needs
    the factor two to clear it to the unit. -/
theorem bmk_point (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (nn : am_mul Q e o n n q) (hk : rc_count Q e o k)
    (qk : am_mul Q e o q k l) (le : IntrinsicSum Q l e v)
    (kv : am_mul Q e o k v A) :
    ∃ s t x y, am_mul Q e o n s e ∧ IntrinsicSum Q l s t ∧
      am_mul Q e o q x e ∧ am_mul Q e o t x y ∧
      BUPoint Q e o A o x y ∧ BPoAt Q e o n n x := by
  have hn := prime.1
  have hq := count_mul w hn hn nn
  have hl := count_mul w hq hk qk
  have hv := rc_succ hl le
  have hA := count_mul w hk hv kv
  obtain ⟨s,rs,_,_,ns,_⟩ := am_inverse w (cd_axis w hn) prime.2.1
  have hs := zr_div w hn prime.2.1 (zr_whole w (.inl (count_one w))) ns
  obtain ⟨x,ss,_⟩ := am_total w rs s
  have nx := bhc_assoc w ns ss am_one_left
  have qx := am_compose w nn nx ns
  have hx := zr_mul w hs hs ss
  have rx := zr_axis w hx
  obtain ⟨t,ls⟩ := (an_group w).reversible.toProbeSum.total l s
  have ht := zr_add w (zr_whole w (.inl hl)) hs ls
  have rt := zr_axis w ht
  obtain ⟨y,tx,_⟩ := am_total w rt x
  obtain ⟨u,tt,_⟩ := am_total w rt t
  obtain ⟨d,lv,_⟩ := am_total w (cd_axis w hl) v
  have dx := bmk_square w hl ((ri_double w two).mp ns) ls le ss lv tt
  have qA := bhc_assoc w qk kv lv
  have dX := am_compose w (aq_comm w qA (cd_axis w hA)) qx (am_one_right w (cd_axis w hA))
  obtain ⟨i,xx,_⟩ := am_total w rx x
  obtain ⟨j,xu,_⟩ := am_total w rx u
  have ai := ag_distrib w dx (aq_comm w dX rx) xx xu
  obtain ⟨r,xi,_⟩ := am_total w rx i
  obtain ⟨a,Ax,_⟩ := am_total w (cd_axis w hA) x
  obtain ⟨z,xj,_⟩ := am_total w rx j
  have ty := bhc_assoc w tt tx (aq_comm w xu (zr_axis w (zr_mul w ht ht tt)))
  have yy := am_compose w (aq_comm w tx rx) ty xj
  have ra := ag_distrib w (an_swap w ai) xi (aq_comm w Ax rx) xj
  have zo : IntrinsicSum Q z o z := (rc_add_zero w am_refl).mpr am_refl
  exact ⟨s,t,x,y,ns,ls,qx,tx,
    ⟨hx,zr_mul w ht hx tx,r,a,z,z,z,⟨i,xx,xi⟩,Ax,ra,zo,yy,zo⟩,
    s,n,e,nx,.inl hn,ns,.inl (count_one w),bp_odd_one w prime⟩

#print axioms bmk_square
#print axioms bmk_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
