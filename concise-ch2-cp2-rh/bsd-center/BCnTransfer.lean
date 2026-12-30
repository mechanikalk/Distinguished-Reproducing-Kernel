import BCnGap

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Move a common factor from one radius to the other before
    multiplying the discrepancy. -/
theorem bcn_transfer (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hu : Whole Q e o u) (pu : am_mul Q e o p u v) (small : Box Q e o v a)
    (pb : am_mul Q e o p b c) (gap : BCnGap Q e o x y c)
    (ux : am_mul Q e o u x i) (uy : am_mul Q e o u y j) (ab : am_mul Q e o a b t) :
    BCnGap Q e o i j t := by
  obtain ⟨z,yz,box⟩ := gap
  obtain ⟨r,uz,_⟩ := am_total w (ad_axis w ux) z
  obtain ⟨q,pr,_⟩ := am_total w (cd_axis w hp) r
  obtain ⟨g,_,pt⟩ := cd_mul w hp (count_mul w ha hb ab)
  exact ⟨r,ag_distrib w yz uy uz ux,be_drop w hp np (count_mul w ha hb ab)
    (whole_mul w hu (be_integer w box) uz) pr pt
    (bq_box_mul w small box (am_compose w pu uz pr) (packet_commute w pb ab pt))⟩

/-- Clear the product D=b·(d c) in one summand. On the left is
    k·l·M·J and on the right k·W·(q·M), where D q=l. -/
theorem bcn_clear (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hk : rc_count Q e o k) (hq : rc_count Q e o q) (hu : Whole Q e o u)
    (hd : rc_count Q e o d) (hc : rc_count Q e o c)
    (dq : am_mul Q e o d q l) (qu : am_mul Q e o q u y)
    (uz : am_mul Q e o u z x) (dz : am_mul Q e o d z t)
    (kl : am_mul Q e o k l i) (kv : am_mul Q e o k v j)
    (ix : am_mul Q e o i x r) (jy : am_mul Q e o j y s)
    (pk : am_mul Q e o p k m) (mu : am_mul Q e o m u g)
    (pb : am_mul Q e o p b B) (hb : rc_count Q e o b) (gap : BCnGap Q e o t v B)
    (small : Box Q e o g c) (qc : am_mul Q e o q c a) (ab : am_mul Q e o a b h) :
    BCnGap Q e o r s h := by
  have hy := whole_mul w (.inl hq) hu qu
  have ry := am_star_axis w (whole_real w hy)
  obtain ⟨f,ky,_⟩ := am_total w (cd_axis w hk) y
  have hf := whole_mul w (.inl hk) hy ky
  have rf := am_star_axis w (whole_real w hf)
  obtain ⟨l₁,lu,_⟩ := am_total w (cd_axis w (count_mul w hd hq dq)) u
  obtain ⟨f₁,klu,_⟩ := am_total w (cd_axis w hk) l₁
  have df := packet_commute w ky (bhc_assoc w dq qu lu) klu
  have ft := bhc_assoc w (aq_comm w df rf) dz
    (am_compose w (am_compose w kl lu klu) uz ix)
  have fv := am_compose w (aq_comm w ky ry) kv (aq_comm w jy ry)
  obtain ⟨M,pf,_⟩ := am_total w (cd_axis w hp) f
  have qg := packet_commute w mu qu (am_compose w pk ky pf)
  exact bcn_transfer w hp np (count_mul w hq hc qc) hb hf pf
    (bq_box_mul w (be_self w hq) small qg qc) pb gap ft fv ab

#print axioms bcn_transfer
#print axioms bcn_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
