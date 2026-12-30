import BRReach
import BRMinimum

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
variable {S₀ : X → X → Prop}

/-- At the blank ordinate one cannot use a tangent. Start with its
    line to the reflected point, then use the two live points on that
    line to recover every representative of the anchor. -/
theorem br_all (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (Wn : IntrinsicSum Q W n o) (first : BJPoint Q e o c e q)
    (loop : BRLoop Q e o n c) (gen : BHOne Q e o n j c W)
    (hw : am_mul Q e o h W V) (bj : am_mul Q e o b j Y)
    (closed : BHClosed Q e o d k S₀) (base : S₀ V o) (start : S₀ d Y)
    (pt : BJPoint Q e o k a A) : S₀ a A := by
  obtain ⟨hh,nh,hb,nb⟩ := br_units w ch
  have hn := ch.2.2.2.2.1
  have bo := am_zero_right w (zr_axis w hb)
  have hj := aq_live w nn (ri_two_live w two) (ri_two_live w two)
  have seed := br_start w ch (br_turn w ch loop) gen.2.1 hn bj (aq_live w bj nb hj) closed start
  obtain ⟨u,he,_⟩ := am_total w (zr_axis w hh) e
  obtain ⟨v,bq,_⟩ := am_total w (zr_axis w hb) q
  have left := br_send w ch hw bo gen.1
  have right := br_send w ch hn bj gen.2.1
  have mid := br_send w ch he bq first
  have original := ((br_incidence w ch hw bo).2 n j e d Y u hn bj he).mp
    (bg_original w two en nn Wn).1
  have got := closed V o d Y u v left right mid original base start
  have anchor : BRPull Q e o h b S₀ W o := by
    intro z Z hz bz
    have back := ((br_incidence w ch hn bj).2 e q W u v z he bq hz).mp (bh_anchor w two en nn Wn)
    exact closed d Y u v z Z right mid (br_send w ch hz bz gen.1) back start got
  obtain ⟨x,hx⟩ := by_div w (zr_axis w hh) nh a
  obtain ⟨U,bu⟩ := by_div w (zr_axis w hb) nb A
  have old := (br_incidence w ch hx bu).1.mpr pt
  exact gen.2.2.2.1 _ (br_pull w ch closed) anchor seed x U old a A hx bu

/-- The lines alone give the same generation, minimality and escape
    assertions after the change of units. -/
theorem br_generate (w : rw_marked Q e o f M D P) (ch : BRScale Q e o n c d k r h b)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (Wn : IntrinsicSum Q W n o) (first : BJPoint Q e o c e q)
    (loop : BRLoop Q e o n c) (gen : BHOne Q e o n j c W)
    (Vd : IntrinsicSum Q V d o) (bj : am_mul Q e o b j Y) (nd : ¬ SameRow Q d o) :
    BHOne Q e o d Y k V := by
  obtain ⟨hh,_,hb,_⟩ := br_units w ch
  have hn := ch.2.2.2.2.1
  have bo := am_zero_right w (zr_axis w hb)
  obtain ⟨u,hu,_⟩ := am_total w (zr_axis w hh) W
  have ud := ag_distrib w Wn hu hn (am_zero_right w (zr_axis w hh))
  have hw := am_move w hu am_refl am_refl
    ((an_group w).cancel (an_swap w ud) (an_swap w Vd) am_refl)
  have cube := ch.2.2.2.2.2.2
  have smooth : ¬ FibreSingular Q e o k :=
    fun bad => nd ((hs_cube_zero w cube).mp ((fibre_singular w).mp bad))
  have nj := aq_live w nn (ri_two_live w two) (ri_two_live w two)
  exact ⟨br_send w ch hw bo gen.1,br_send w ch hn bj gen.2.1,
    fun _ _ => br_blank w ch gen hw,
    fun _ closed base start _ _ => br_all w ch two en nn Wn first loop gen hw bj closed base start,
    fun _ _ => br_minimum w ch loop gen smooth hw nj bj,
    fun yes => gen.2.2.2.2.2.1 ((br_reach w ch loop gen.2.1 nj bj hw bo).mpr yes),
    fun _ _ => br_escape w ch loop gen nj bj⟩

#print axioms br_all
#print axioms br_generate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
