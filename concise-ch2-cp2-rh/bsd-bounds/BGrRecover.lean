import BGrMesh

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

/-- Recover the test at every index from a single growing family of
    powers. For magnification m use only the band c = 8mKp². -/
theorem bgr_recover (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hK : rc_count Q e o E) (nK : ¬ SameRow Q E o)
    (linear : BGrLinear Q e o E G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (mesh : BGrMesh Q e o p G) : BOThin Q e o G := by
  intro m hm nm
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have live : ∀ x y, rc_count Q e o x → ¬ SameRow Q x o → IntrinsicSum Q x x y →
      ¬ SameRow Q y o := by
    intro x y hx nx xx yo
    exact nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hx)
      ((ag_rows w am_refl am_refl yo).mp xx)).1
  obtain ⟨a,ha,mk⟩ := cd_mul w hm hK
  have na := aq_live w mk nm nK
  obtain ⟨A,aa⟩ := plus a a
  obtain ⟨B,AA⟩ := plus A A
  have hA := count_add w ha ha aa
  have hB := count_add w hA hA AA
  have nB := live A B hA (live a A ha na aa) AA
  obtain ⟨i,mm⟩ := plus m m
  obtain ⟨j,ii⟩ := plus i i
  obtain ⟨l,jj⟩ := plus j j
  have hi := count_add w hm hm mm
  have hj := count_add w hi hi ii
  have nl := live j l hj (live i j hi (live m i hm nm mm) ii) jj
  obtain ⟨v,hv,pp⟩ := cd_mul w hp hp
  obtain ⟨g,hg,vb⟩ := cd_mul w hv hB
  obtain ⟨c,gg⟩ := plus g g
  obtain ⟨b,hb,test⟩ := mesh l c (count_add w hj hj jj) nl (count_add w hg hg gg)
  obtain ⟨s,bs⟩ := plus b e
  obtain ⟨S,ss⟩ := plus s s
  have hs := rc_succ hb bs
  obtain ⟨N,hN,after⟩ := bb_middle_after w hB (count_add w hs hs ss)
  refine ⟨N,hN,?_⟩
  intro n u x z hn _ Nn read mu nn
  obtain ⟨bn,sn,_⟩ := after n Nn
  obtain ⟨k,d,r,q,V,y,pow,hd,nd,dd,br,qn,pV,Vq,ny⟩ := bgr_scale w hp np ne hB nB hn bn
  have vy := am_move w Vq (am_congr w pV pp am_refl am_refl) am_refl am_refl
  have gr := am_compose w vb br vy
  obtain ⟨Y,yy⟩ := plus y y
  obtain ⟨Z,_,cz⟩ := cd_mul w (count_add w hg hg gg) (count_mul w hd hd dd)
  have cy := am_move w cz am_refl am_refl (grp.single (ad_right w grp gg gr gr cz) yy)
  have hit : ∀ x, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o s x →
      CountDvd Q e o d x → Within Q e o r x →
      ∀ t, IntrinsicSum Q n n t → Within Q e o x t → BGrTest Q e o G l x := by
    intro x hx nx sx dx rx t nt xt
    exact test x k d r Y hx nx (within_trans w ⟨e,count_one w,bs⟩ sx)
      pow dx dd cy rx (within_trans w xt (bds_harmonic_add w ny ny nt yy))
  exact bgr_between w data hK linear hm mk na aa AA mm ii jj hn hd nd dd br qn hs
    (roc_live w hb bs) ss sn hit u x z read mu nn

#print axioms bgr_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
