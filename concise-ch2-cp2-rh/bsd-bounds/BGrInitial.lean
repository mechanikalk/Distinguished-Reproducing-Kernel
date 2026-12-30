import BGrPair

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

/-- A linear bound at every input of the original coefficient, with
    the original omissions. No point, strict trace bound or further
    exclusion is required. -/
theorem bgr_initial (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nx : BUCoeff Q e o A B h n x) : Box Q e o x n := by
  have law := bu_law w hA hB hh
  have data := bu_data w law
  refine row_count_descent w (fun n => ∀ x, ¬ SameRow Q n o →
    BUCoeff Q e o A B h n x → Box Q e o x n) ?_ hn x nn nx
  intro n hn ih x nn nx
  rcases hs_row_cases w n e with ne|nonunit
  · have xe := data.2.2 n e x e hn nn ne nx (bu_start am_refl am_refl)
    exact bo_box w (am_trans ne (am_rev xe)) (be_self w hn)
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn nonunit
  rcases cd_decide w hp.1 hh with hit|keep
  · exact ⟨o,rc_null am_refl,⟨n,hn,((an_group w).reversible.toProbeSum.zero
      (ra_origin w) n).1⟩,.inl (bu_omit w law hp hit pn nx)⟩
  obtain ⟨m,hm,pm⟩ := pn
  have nm := fun mo => nn ((am_zero w pm).mpr (.inr mo))
  have mn := cd_drop w hm hp.1 nn (aq_comm w pm (cd_axis w hm)) hp.2.2.1
  obtain ⟨a,fp⟩ := data.1 p hp.1 hp.2.1
  have box := be_column_box w hA hB hh hp keep fp
  obtain ⟨y,my⟩ := data.1 m hm nm
  rcases cd_decide w hp.1 hm with ⟨b,hb,pb⟩|miss
  · have nb := fun bo => nm ((am_zero w pb).mpr (.inr bo))
    have bm := divisor_within w hb nm ⟨p,hp.1,aq_comm w pb (cd_axis w hb)⟩
    obtain ⟨z,bz⟩ := data.1 b hb nb
    obtain ⟨l,r,pz,ay,xl⟩ := be_column_pair w law hp keep fp hb pb pm bz my nx
    obtain ⟨q,bq⟩ := (bk_stride w data hp.1 hp.2.1).1 b hb nb
    obtain ⟨u,v,pu,az,yu⟩ := be_column_multiple w law hp keep fp hb pb my bz bq
    refine bgr_pair w hp box hb pb pm (ih b hb (bh_then w bm mn) z nb bz) ?_ pz ay xl az yu
    rcases bq with ⟨c,hc,pc,cq⟩|⟨_,qo⟩
    · have cm := within_trans w (divisor_within w hc nb ⟨p,hp.1,aq_comm w pc (cd_axis w hc)⟩) bm
      exact bq_box_mul w (be_self w hp.1) (ih c hc (bh_then w cm mn) q
        (fun co => nb ((am_zero w pc).mpr (.inr co))) cq) pu pc
    exact ⟨o,rc_null am_refl,⟨b,hb,((an_group w).reversible.toProbeSum.zero
      (ra_origin w) b).1⟩,.inl ((am_zero w pu).mpr (.inr qo))⟩
  have ax := (bsp_factor_base w law) p e p m n a y x hp (rpow_one w (cd_axis w hp.1))
    hm miss pm fp my nx
  exact bq_box_mul w box (ih m hm mn y nm my) ax pm

#print axioms bgr_initial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
