import BCnTerm
import BCnCollect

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

/-- Fading of the earlier totals controls the accumulated discrepancy
    at every clearing scale. The next totals need not fade here. -/
theorem bcn_mix (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (thin : BOThin Q e o G) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ B, rc_count Q e o B ∧ ∀ n l s t j a b u v i r z x y,
      rc_count Q e o n → Within Q e o B n → rc_count Q e o l →
      am_mul Q e o n n s → am_mul Q e o n s t → am_mul Q e o l t j → IntrinsicSum Q j j z →
      BCnC Q e o n a → IntrinsicSum Q a a b →
      BOScan Q e o (BOTotal Q e o (BODiv Q e o G)) o n u →
      BOScan Q e o (BCnPart Q e o G l) o n v →
      am_mul Q e o k l i → am_mul Q e o k b r →
      am_mul Q e o i u x → am_mul Q e o r v y → BCnGap Q e o x y z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨p,hp,four⟩ := cd_mul w hd hd
  obtain ⟨m,hm,pk⟩ := cd_mul w hp hk
  obtain ⟨L,hL,late⟩ := thin m hm (aq_live w pk (aq_live w four nd nd) nk)
  have totals : BOData Q e o (BOTotal Q e o G) := bo_sum_data w (bo_sum_data w data)
  obtain ⟨A,hA,early⟩ := bds_finite w totals hL
  obtain ⟨C,hC,mA⟩ := cd_mul w hm hA
  obtain ⟨B,hB,LC⟩ := cd_mul w hL hC
  refine ⟨B,hB,?_⟩
  intro n l s t j a b u v i r z x y hn Bn hl nn ns lt jj vol aa read mass kl kb iu rv
  have ha := (bcn_cube w hn vol nn ns).1
  have hb := count_add w ha ha aa
  obtain ⟨R,hR,ls⟩ := cd_mul w hl (count_mul w hn hn nn)
  obtain ⟨S,_,CR⟩ := cd_mul w hC hR
  refine bcn_collect w (count_mul w hk hl kl) (count_mul w hk hb kb) hL hC LC Bn hn hR
    CR (packet_commute w ls ns lt) jj ?_ (bcn_abel w data hn read) mass iu rv
  intro D I X Y U V hD nD DI _ term part iX rY
  have both := bcn_term w data hn vol aa nn ls two four hk pk kl kb hC CR hD nD DI term part iX rY
  exact ⟨fun DL => both.1 (fun g z' obs mg =>
      bq_box_mul w (be_self w hm) (early D g hD nD DL obs) mg mA),
    fun LD => both.2 (fun g z' f obs => late D g z' f hD nD LD obs)⟩

#print axioms bcn_mix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
