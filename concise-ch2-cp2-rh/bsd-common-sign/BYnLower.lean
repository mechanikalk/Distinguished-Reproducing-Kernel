import BYnLong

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- One threshold works for every finite upper endpoint. The second
    outcome always gives a witness in the original requested interval. -/
def BYnStage (Q : X → X → Prop) (e o : X) (F G : X → X → Prop)
    (i t a l b k r : X) : Prop :=
  ∃ c, rc_count Q e o c ∧ ∀ m, rc_count Q e o m →
    BYnBand Q e o G k r c m ∨ BYnFound Q e o F G i t a l b m

/-- Lower the radius r+1 to r. When r ≥ s = d+1, d(r+1)+1 ≤ sr.
    The cap on the whole prefix is used for the outer corrections and
    long products. The shorter products only use the preceding stage. -/
theorem byn_lower (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (sk : am_mul Q e o s k v) (vv : IntrinsicSum Q v v l)
    (hb : rc_count Q e o b) (hR : rc_count Q e o r₁) (nR : ¬ SameRow Q r₁ o)
    (rs : am_mul Q e o r₁ s g) (dg : am_mul Q e o d g a)
    (first : ∀ m, rc_count Q e o m → BYnBand Q e o G k r₁ o m ∨
      BYnFound Q e o (BUCoeff Q e o A B h) G i t a l b m)
    (hr : rc_count Q e o r) (sr : Within Q e o s r) (re : IntrinsicSum Q r e u)
    (old : BYnStage Q e o (BUCoeff Q e o A B h) G i t a l b k u) :
    BYnStage Q e o (BUCoeff Q e o A B h) G i t a l b k r := by
  have src := bu_data w (bu_law w hA hB hh)
  obtain ⟨hi,data⟩ := bo_layer w src path
  have grp := an_group w
  have hs := rc_succ hd ds
  have ns := roc_live w hd ds
  have hu := rc_succ hr re
  obtain ⟨D',hD,du⟩ := cd_mul w hd hu
  obtain ⟨d',_,dr⟩ := cd_mul w hd hr
  obtain ⟨y,_,sy⟩ := cd_mul w hs hr
  obtain ⟨z,ae⟩ := grp.reversible.toProbeSum.total D' e
  have ga := ag_distrib w re dr (am_one_right w (cd_axis w hd)) du
  have zy := bds_harmonic_add w (bo_inside w) sr (az_rotate w ga ds ae)
    (ad_right w grp ds dr am_one_left sy)
  obtain ⟨c,hc,prior⟩ := old
  obtain ⟨f',hf,back⟩ := brc_start w hc
  obtain ⟨q,hq,win⟩ := byn_window w hf
  obtain ⟨x,hx,err⟩ := byn_error w data hi hs ns hk sk vv hR nR
  obtain ⟨j,hj,both⟩ := bb_middle_after w hq hx
  obtain ⟨p,hp,all⟩ := bb_middle_after w hb hj
  refine ⟨p,hp,?_⟩
  intro m hm
  rcases first m hm with cap|hit
  · rcases prior m hm with last|hit
    · refine byn_scan w data hp hm ?_
      intro i' n X' hi' step pn nm _ read
      have hn := rc_succ hi' step
      have nn := roc_live w hi' step
      obtain ⟨bn,jn,_⟩ := all n pn
      obtain ⟨qn,xn,_⟩ := both n jn
      have parts : ∀ j u' H z, BRcProduct Q e o t j u' → ¬ SameRow Q j o → Within Q e o u' n →
          BYnRange Q e o a j u' n →
          BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u') (BUCoeff Q e o A B h)) i H →
          BOTotal Q e o H n z → BEBox Q e o v D' n z := by
        rintro j' u' H z' prod nj un (⟨w',y',uu,wu,yn⟩|aj) part obs
        · refine byn_local w hA hB hh hd nd ds gap path hk hu hf sk du hi' step ?_ prod nj un
            (win n u' w' y' hn qn (brc_data w prod).2.1 uu wu yn) part obs
          intro r' y hr' ri late line
          rcases hs_row_cases w r' o with ro|nr
          · exact be_blank w hk hu ro line
          exact last r' y hr' nr (back r' hr' late)
            (within_trans w ri (within_trans w ⟨e,count_one w,step⟩ nm)) line
        exact be_more w hn (be_pos w hD (aq_live w du nd (roc_live w hr re)))
          (byn_long w hA hB hh hd nd ds gap path hk sk hR nR rs dg cap prod aj part hn nm obs)
      rcases byn_peak w src path hs ns hk hr (count_one w) (am_one_live w) hD
          sk vv sy ae zy hn nn read (fun z' => err m n z' cap hn nn xn nm) parts with ok|found
      · exact .inl ok
      exact .inr ⟨n,hn,nn,bn,nm,found⟩
    exact .inr hit
  exact .inr hit

#print axioms BYnStage
#print axioms byn_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
