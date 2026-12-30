import BHForm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {A B C F G H K L R S T U V W Z : X}

/-- Put c = 2a and K = 4A. Then bK(1−m) = cG for the signed
    count G = 2(ab−abm). No assumption on the sign of m is used. -/
theorem bhl_whole (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (nn : am_mul Q e o n n j)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (aa : am_mul Q e o a a A) (jA : am_mul Q e o j A K)
    (ab : am_mul Q e o a b h) (hm : am_mul Q e o h m l) (hl : Whole Q e o l)
    (my : IntrinsicSum Q m y e) (Ky : am_mul Q e o K y H)
    (na : am_mul Q e o n a c) (bH : am_mul Q e o b H R) :
    ∃ G, Whole Q e o G ∧ am_mul Q e o c G R := by
  have grp := an_group w
  have rn := ad_axis w nn
  have ra := ad_axis w aa
  have rb := ad_axis w bH
  have rc := am_closed w na ra
  obtain ⟨t,hy,_⟩ := am_total w (ad_axis w hm) y
  have lt := ag_distrib w my hm hy (am_one_right w (ad_axis w hm))
  obtain ⟨_,opp⟩ := grp.reversible.onto l o
  have ht := whole_add w (.inl (count_mul w ha hb ab)) (whole_neg w hl opp)
    (ro_back w (an_swap w lt) opp)
  obtain ⟨G,nt,_⟩ := am_total w rn t
  have hG := whole_mul w (.inl (count_add w (count_one w) (count_one w) two)) ht nt
  obtain ⟨F,ah,_⟩ := am_total w ra h
  obtain ⟨_,jF,_⟩ := am_total w (ad_axis w jA) F
  obtain ⟨_,nh,_⟩ := am_total w rn h
  have Kb := am_compose w jA (am_compose w aa ab ah) jF
  have cf := aq_quad w nn ah na nh jF
  have fy := am_compose w (aq_comm w Kb rb) Ky bH
  obtain ⟨_,cG,_⟩ := am_total w rc G
  have same := am_congr w (am_compose w cf (am_compose w nh hy nt) cG) fy am_refl am_refl
  exact ⟨G,hG,am_move w cG am_refl am_refl same⟩

/-- The intercept square gives K·T = B·p². Multiplying by the
    common square s² = d² gives K·(du)² = (bH)² = K·G².
    Only K is cancelled, so either sign for the root u works. -/
theorem bhl_square (w : rw_marked Q e o f M D P)
    (nK : ¬ SameRow Q K o) (cc : am_mul Q e o c c K)
    (bb : am_mul Q e o b b B) (KT : am_mul Q e o K T V)
    (BW : am_mul Q e o B W V) (pp : am_mul Q e o p p W)
    (ss : am_mul Q e o s s S) (dd : am_mul Q e o d d S)
    (sp : am_mul Q e o s p H) (bH : am_mul Q e o b H R)
    (hG : Whole Q e o G) (cG : am_mul Q e o c G R)
    (uu : am_mul Q e o u u T) :
    ∃ v, am_mul Q e o d u v ∧ Whole Q e o v := by
  have rS := am_closed w ss (ad_axis w ss)
  obtain ⟨_,ST,_⟩ := am_total w rS T
  obtain ⟨_,SW,_⟩ := am_total w rS W
  obtain ⟨_,SV,_⟩ := am_total w rS V
  obtain ⟨_,du,_⟩ := am_total w (ad_axis w dd) u
  have sq := rr_square_product w dd uu du ST
  have HH := rr_square_product w ss pp sp SW
  have RR := rr_square_product w bb HH bH (packet_commute w SW BW SV)
  obtain ⟨F,GG,_⟩ := am_total w (am_star_axis w (whole_real w hG)) G
  obtain ⟨_,KF,_⟩ := am_total w (ad_axis w KT) F
  have same := am_congr w (rr_square_product w cc GG cG KF) RR am_refl am_refl
  have eq := (am_cancel w nK KF (packet_commute w ST KT SV)).mpr same
  rcases rr_square_split w (am_move w GG am_refl am_refl eq) sq with row|opp
  · exact ⟨G,am_move w du am_refl am_refl (am_rev row),hG⟩
  exact ⟨_,du,whole_neg w hG opp⟩

#print axioms bhl_whole
#print axioms bhl_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
