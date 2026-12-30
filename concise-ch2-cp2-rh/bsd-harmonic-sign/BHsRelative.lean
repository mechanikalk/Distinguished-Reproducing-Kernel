import BHsRatio
import BHsBracket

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

/-- Compare the signed reciprocal total to the absolute reciprocal total
    at the same endpoint and in the same units. -/
def BHsRelative (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ B, rc_count Q e o B ∧ ∀ n l z a y,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o B n →
      rc_count Q e o l → ¬ SameRow Q l o →
      BOTotal Q e o (BSpSlice Q e o G l) n z →
      BOTotal Q e o (BSpSlice Q e o (BSmSize Q e o G) l) n a →
      am_mul Q e o k z y → Box Q e o y a

theorem bhs_relative (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (scale : BMagCover Q e o s (BSmSize Q e o G))
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (next : BOThin Q e o (BODiv Q e o G)) : BHsRelative Q e o G := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨p,hp,four⟩ := cd_mul w hd hd
  obtain ⟨q,hq,eight⟩ := cd_mul w hd hp
  have nq := aq_live w eight nd (aq_live w four nd nd)
  obtain ⟨t,ss⟩ := plus s s
  have ht := count_add w hs hs ss
  have nt := aq_live w ((ri_double w two).mpr ss) nd ns
  obtain ⟨D₁,hD,tt⟩ := cd_mul w ht ht
  obtain ⟨a,dd⟩ := plus D₁ D₁
  have ha := count_add w hD hD dd
  have na := aq_live w ((ri_double w two).mpr dd) nd (aq_live w tt nt nt)
  obtain ⟨b,aa⟩ := plus a a
  have hb := count_add w ha ha aa
  have nb := aq_live w ((ri_double w two).mpr aa) nd na
  obtain ⟨g,hg,bg⟩ := cd_mul w hb hs
  obtain ⟨c,hc,qg⟩ := cd_mul w hq hg
  have nc := aq_live w qg nq (aq_live w bg nb ns)
  obtain ⟨F₁,hF,ck⟩ := cd_mul w hc hk
  obtain ⟨C,hC,avg⟩ := bhs_average w data (biv_first w data next am_refl)
    hF (aq_live w ck nc nk)
  obtain ⟨a₁,ha₁,sq⟩ := cd_mul w hs hs
  obtain ⟨b₁,dbl⟩ := plus a₁ a₁
  obtain ⟨B,hB,both⟩ := bb_middle_after w hC (count_add w ha₁ ha₁ dbl)
  refine ⟨B,hB,?_⟩
  intro n l z a' y hn nz Bn hL nL mean size kz
  obtain ⟨Cn,bn,_⟩ := both n Bn
  obtain ⟨x,i,m,q',j,u,N,hx,nx,sx,ii,mq,qn,tx,jj,uN,nN⟩ :=
    bhs_bracket w hs ns ss hn sq dbl bn
  have hj := count_mul w ht hx tx
  have hu := count_mul w hj hj jj
  have hN := count_add w hu hu uN
  exact bhs_ratio w data scale hs ns hn nz hk hF two four eight ss ht nt
    tt dd aa hb hg bg qg nc ck hx nx sx ii mq qn tx jj uN nN
    (fun _ _ _ _ _ => avg N _ _ _ _ _ hN (within_trans w Cn nN)) hL nL mean size kz

#print axioms BHsRelative
#print axioms bhs_relative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
