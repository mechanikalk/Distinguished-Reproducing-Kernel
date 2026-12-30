import BRcStep
import BRcInduct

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
variable {E₀ : X → Prop}

/-- The same gain per occurrence holds throughout the prefix.
    When the current prime has appeared before, remove any one of
    its earlier occurrences to supply the shorter stride. -/
theorem brc_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hm : rc_count Q e o m)
    (back : ∀ u v r q n m, rc_count Q e o u → rc_count Q e o r → rc_count Q e o q →
      ¬ SameRow Q q o → ¬ SameRow Q q e → am_mul Q e o r u v →
      (∀ z, am_mul Q e o r r z → Within Q e o q z) →
      rc_count Q e o n → rc_count Q e o m → W v n → BENear Q e o q n m → W u m)
    (early : ∀ n z, rc_count Q e o n → Within Q e o n m → W e n →
      BOTotal Q e o G n z → BEBox Q e o k r n z)
    (prod : BRcProduct Q e o t j u) :
    ∀ x y a b c H n z, rpow_at Q e o s j x → rpow_at Q e o d j y →
      am_mul Q e o x k a → am_mul Q e o y r b → am_mul Q e o u m c →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      rc_count Q e o n → Within Q e o n c → W u n → BOTotal Q e o H n z → BEBox Q e o a b n z := by
  have hs := rc_succ hd ds
  refine brc_induct w prod (fun j u =>
    ∀ x y a b c H n z, rpow_at Q e o s j x → rpow_at Q e o d j y →
      am_mul Q e o x k a → am_mul Q e o y r b → am_mul Q e o u m c →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      rc_count Q e o n → Within Q e o n c → W u n → BOTotal Q e o H n z → BEBox Q e o a b n z)
    ?_ ?_
  · intro j jo
    intro x y a b c H n z sx dy xk yr em more hn nc good total
    have xe := (rpow_zero_iff w (cd_axis w hs) jo).mp sx
    have ye := (rpow_zero_iff w (cd_axis w hd) jo).mp dy
    have cm := am_congr w em am_one_left am_refl am_refl
    obtain ⟨v,orig,vz⟩ := bic_unit w (bu_data w (bu_law w hA hB hh)) path more total hn
    have nm := within_trans w nc ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr cm⟩
    obtain ⟨l,q,g,kv,sq,rq,bound⟩ := early n v hn nm good orig
    exact ⟨l,q,g,am_move w kv (am_congr w am_one_left xk (am_rev xe) am_refl) vz am_refl,sq,
      am_move w rq (am_congr w am_one_left yr (am_rev ye) am_refl) am_refl am_refl,bound⟩
  intro j l u p v pr jl hp pt pu ih prev
  obtain ⟨hj,hu,_⟩ := brc_data w pr
  intro x y a b c H n z sx dy xk yr vm more hn nc good total
  obtain ⟨X',sx',hx⟩ := bmo_pow w hs hj
  obtain ⟨Y',dy',hy⟩ := bmo_pow w hd hj
  obtain ⟨A',ha,Xk⟩ := cd_mul w hx hk
  obtain ⟨B',hb,Yr⟩ := cd_mul w hy hr
  obtain ⟨C',hc,um⟩ := cd_mul w hu hm
  have sa := bhc_assoc w ((rpow_step w sx' jl).mp sx) Xk xk
  have db := bhc_assoc w ((rpow_step w dy' jl).mp dy) Yr yr
  have first : ∀ R, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i R →
      ∀ m' z', rc_count Q e o m' → BENear Q e o p n m' →
        BOTotal Q e o R m' z' → BEBox Q e o A' B' m' z' := by
    intro R old m' z' hm' near read
    have next := back u v p p n m' hu hp.1 hp.1 hp.2.1 hp.2.2.1 pu
      (fun z pp => divisor_within w hp.1 (aq_live w pp hp.2.1 hp.2.1) ⟨p,hp.1,pp⟩)
      hn hm' good near
    obtain ⟨q,_,_,pm,qn,_⟩ := near
    exact ih X' Y' A' B' C' R m' z' sx' dy' Xk Yr um old hm'
      (be_order w hp.1 hp.2.1 hm' hc pm (bhc_assoc w pu um vm) (within_trans w qn nc)) next read
  have square : ∀ q, am_mul Q e o p p q → rc_count Q e o q ∧ ¬ SameRow Q q o ∧ ¬ SameRow Q q e :=
    fun _ pp => ⟨count_mul w hp.1 hp.1 pp,aq_live w pp hp.2.1 hp.2.1,
      fun eq => hp.2.2.1 (factor_one w hp.1 hp.1 (am_move w pp am_refl am_refl eq)).1⟩
  rcases cd_decide w hp.1 hu with hit|fresh
  · obtain ⟨j₀,u₀,sub,prevj,pu₀⟩ := brc_sub w pr hp hit
    obtain ⟨hj₀,hu₀,_⟩ := brc_data w sub
    obtain ⟨g,twice⟩ := (an_group w).reversible.toProbeSum.total B' B'
    refine brc_repeat w hA hB hh hd ds gap hu₀ hp pt pu₀ pu ha hb sa db hn more first twice ?_ total
    intro R old q m' z' pp hm' near read
    obtain ⟨hq,nq,qe⟩ := square q pp
    have next := back u₀ v q q n m' hu₀ hq hq nq qe (am_compose w pp pu₀ pu)
      (fun z qq => divisor_within w hq (aq_live w qq nq nq) ⟨q,hq,qq⟩) hn hm' good near
    obtain ⟨y',_,_,qm,yn,_⟩ := near
    obtain ⟨x₀,s₀,hx₀⟩ := bmo_pow w hs hj₀
    obtain ⟨y₀,d₀,hy₀⟩ := bmo_pow w hd hj₀
    obtain ⟨a₀,_,xk₀⟩ := cd_mul w hx₀ hk
    obtain ⟨b₀,hb₀,yr₀⟩ := cd_mul w hy₀ hr
    obtain ⟨c₀,hc₀,um₀⟩ := cd_mul w hu₀ hm
    have sa₀ := bhc_assoc w ((rpow_step w s₀ prevj).mp sx') xk₀ Xk
    have db₀ := bhc_assoc w ((rpow_step w d₀ prevj).mp dy') yr₀ Yr
    have qc := am_compose w pp (bhc_assoc w pu₀ um₀ um) (bhc_assoc w pu um vm)
    have cmp := be_order w (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
      hm' hc₀ qm qc (within_trans w yn nc)
    exact brc_twice w hd nd ds hb₀ sa₀ db₀ twice hm'
      (prev j₀ u₀ sub prevj x₀ y₀ a₀ b₀ c₀ R m' z' s₀ d₀ xk₀ yr₀ um₀ old hm' cmp next read)
  refine brc_fresh w hA hB hh hd ds gap hu hp pt fresh pu ha hb sa db hn more first ?_ total
  intro R old q m' z' pp hm' near read
  obtain ⟨hq,nq,qe⟩ := square q pp
  have next := back u v p q n m' hu hp.1 hq nq qe pu
    (fun z pz => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_congr w pp pz am_refl am_refl)⟩) hn hm' good near
  obtain ⟨y',_,_,qm,yn,_⟩ := near
  obtain ⟨g,_,pm⟩ := cd_mul w hp.1 hm'
  have pq := divisor_within w hp.1 nq ⟨p,hp.1,pp⟩
  have gy := be_mono w hm' pq (aq_comm w pm (cd_axis w hm')) (aq_comm w qm (cd_axis w hm'))
  exact ih X' Y' A' B' C' R m' z' sx' dy' Xk Yr um old hm'
    (be_order w hp.1 hp.2.1 hm' hc pm (bhc_assoc w pu um vm)
      (within_trans w gy (within_trans w yn nc))) next read

/-- Without a lower cutoff the estimate controls the entire prefix. -/
theorem brc_scale (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hm : rc_count Q e o m)
    (early : ∀ n z, rc_count Q e o n → Within Q e o n m →
      BOTotal Q e o G n z → BEBox Q e o k r n z)
    (prod : BRcProduct Q e o t j u) :
    ∀ x y a b c H n z, rpow_at Q e o s j x → rpow_at Q e o d j y →
      am_mul Q e o x k a → am_mul Q e o y r b → am_mul Q e o u m c →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      rc_count Q e o n → Within Q e o n c → BOTotal Q e o H n z → BEBox Q e o a b n z := by
  intro x y a b c H n z sx dy xk yr um more hn nc read
  exact brc_local (W:=fun _ _ => SameRow Q e e) w hA hB hh hd nd ds gap path hk hr hm
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => am_refl)
    (fun _ _ hi im _ => early _ _ hi im) prod x y a b c H n z sx dy xk yr um more hn nc am_refl read

#print axioms brc_local
#print axioms brc_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
