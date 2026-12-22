import AbcQuietLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f Y H : X}

/-- Each fresh selected height through Y contributes one witness through H.
    The listing keeps the original heights even when witnesses coincide. -/
theorem abc_mirror_product (w : rw_marked Q e o f M D P)
    (T : X → Prop) (R : X → X → Prop) (live : ∀ c, T c → ¬ SameRow Q c o)
    (test : ∀ c, rc_count Q e o c → T c ∨ ¬ T c)
    (move : ∀ c d, rc_count Q e o c → rc_count Q e o d → SameRow Q c d → T c → T d)
    (carry : ∀ c d v, SameRow Q c d → R c v → R d v)
    (hY : rc_count Q e o Y) (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (choose : ∀ c, rc_count Q e o c → Within Q e o c Y → T c →
      ∃ v, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ Within Q e o v H ∧ R c v) :
    ∃ j u p, rc_count Q e o j ∧ rc_count Q e o u ∧ (¬ SameRow Q u o) ∧
      rpow_at Q e o H j p ∧ Within Q e o u p ∧
      (∀ c, rc_count Q e o c → Within Q e o c Y → T c →
        ∃ v, R c v ∧ CountDvd Q e o v u) ∧
      ∃ S : X → X → Prop,
        (∀ i, rc_count Q e o i → Smaller Q e o i j →
          ∃ c, S i c ∧ Within Q e o c Y ∧ T c) ∧
        ∀ i l c d, S i c → S l d → SameRow Q c d → SameRow Q i l := by
  let stage := fun h => Within Q e o h Y →
    ∃ j u p, rc_count Q e o j ∧ rc_count Q e o u ∧ (¬ SameRow Q u o) ∧
      rpow_at Q e o H j p ∧ Within Q e o u p ∧
      (∀ c, rc_count Q e o c → Within Q e o c h → T c →
        ∃ v, R c v ∧ CountDvd Q e o v u) ∧
      ∃ S : X → X → Prop,
        (∀ i, rc_count Q e o i → Smaller Q e o i j →
          ∃ c, S i c ∧ Within Q e o c h ∧ T c) ∧
        ∀ i l c d, S i c → S l d → SameRow Q c d → SameRow Q i l
  refine rc_induct hY stage ?_ ?_ (abc_within_self w Y)
  · intro h ho _
    have zero : rc_count Q e o o := rc_null am_refl
    obtain ⟨p,Hp,hp,np,_⟩ := abc_power w hH nH zero
    refine ⟨o,p,p,zero,hp,np,Hp,abc_within_self w p,?_,fun _ _ => False,?_,?_⟩
    · intro c hc ch pick
      have high : Smaller Q e o h c := ⟨c,hc,live c pick,
        an_swap w ((rc_add_zero w ho).mpr am_refl)⟩
      exact (read_no_back w high ch).elim
    · intro i hi io
      exact (read_no_back w io ⟨i,hi,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩).elim
    exact fun _ _ _ _ impossible _ _ => impossible.elim
  intro h L hh prev hL LY
  have hL' := rc_succ hh hL
  have le : Within Q e o h L := ⟨e,count_one w,hL⟩
  obtain ⟨j,u,p,hj,hu,nu,Hp,up,cover,S,listed,sep⟩ := prev (within_trans w le LY)
  have cut : ∀ c, rc_count Q e o c → Within Q e o c L →
      Within Q e o c h ∨ SameRow Q c L := by
    intro c hc cL
    rcases abc_order w hL' hc with Lc|small
    · exact .inr (count_bound_antisymm w cL Lc)
    exact .inl (abc_radix_previous w hL small)
  rcases test L hL' with pick|skip
  · obtain ⟨v,hv,nv,vH,Lv⟩ := choose L hL' LY pick
    obtain ⟨J,jJ⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨U,hU,vu⟩ := cd_mul w hv hu
    have hp := abc_power_count w hH Hp
    obtain ⟨A,_,HA⟩ := cd_mul w hH hp
    let F := fun i c => (S i c ∧ ¬ SameRow Q c L) ∨ (SameRow Q i j ∧ SameRow Q c L)
    refine ⟨J,U,A,rc_succ hj jJ,hU,aq_live w vu nv nu,
      rpow_succ Hp jJ HA,abc_mul_mono w hv hp vH up vu HA,?_,F,?_,?_⟩
    · intro c hc cL chosen
      rcases cut c hc cL with ch|same
      · obtain ⟨t,ct,tu⟩ := cover c hc ch chosen
        exact ⟨t,ct,cd_trans w tu ⟨v,hv,aq_comm w vu (cd_axis w hu)⟩⟩
      exact ⟨v,carry L c v (am_rev same) Lv,u,hu,vu⟩
    · intro i hi iJ
      rcases abc_order w hj hi with ji|ij
      · exact ⟨L,.inr ⟨count_bound_antisymm w (abc_radix_previous w jJ iJ) ji,am_refl⟩,
          abc_within_self w L,pick⟩
      obtain ⟨c,ic,ch,chosen⟩ := listed i hi ij
      have diff : ¬ SameRow Q c L := by
        intro same
        obtain ⟨g,hg,cg⟩ := ch
        exact read_no_back w ⟨e,count_one w,am_one_live w,hL⟩
          ⟨g,hg,(ag_rows w same am_refl am_refl).mp cg⟩
      exact ⟨c,.inl ⟨ic,diff⟩,within_trans w ch le,chosen⟩
    intro i l c d ic ld cd
    rcases ic with ⟨old,ne⟩|⟨ij,cL⟩
    · rcases ld with ⟨other,_⟩|⟨_,dL⟩
      · exact sep i l c d old other cd
      exact (ne (am_trans cd dL)).elim
    rcases ld with ⟨_,ne⟩|⟨lj,_⟩
    · exact (ne (am_trans (am_rev cd) cL)).elim
    exact am_trans ij (am_rev lj)
  refine ⟨j,u,p,hj,hu,nu,Hp,up,?_,S,?_,sep⟩
  · intro c hc cL chosen
    rcases cut c hc cL with ch|same
    · exact cover c hc ch chosen
    exact (skip (move c L hc hL' same chosen)).elim
  intro i hi ij
  obtain ⟨c,ic,ch,chosen⟩ := listed i hi ij
  exact ⟨c,ic,within_trans w ch le,chosen⟩

#print axioms abc_mirror_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
