import AbcWord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f B a b c d i l n p s t u v : X}

/-- A factor of degree h takes h + 1 digits, then one more digit
    records h. Starting below B^a, the final word lies strictly below
    B^(a + v + 2l), where v sums the degrees in the layout. -/
theorem abc_word_length (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (lay : AbcLayout Q e o B l n s u v) (vb : Smaller Q e o v B)
    (hi : rc_count Q e o i) (ip : Smaller Q e o i p)
    (bp : rpow_at Q e o B a p) (av : IntrinsicSum Q a v b)
    (bl : IntrinsicSum Q b l c) (cl : IntrinsicSum Q c l d) (bt : rpow_at Q e o B d t) :
    ∃ j, rc_count Q e o j ∧ Smaller Q e o j t ∧ AbcWord Q e o B l n i j := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  let S := fun k m y => ∃ A C E T J,
    IntrinsicSum Q a y A ∧ IntrinsicSum Q A k C ∧ IntrinsicSum Q C k E ∧
    rpow_at Q e o B E T ∧ rc_count Q e o J ∧ Smaller Q e o J T ∧ AbcWord Q e o B k m i J
  have build : S l n v := by
    refine (lay (fun k m _ _ y => rc_count Q e o y ∧ (Smaller Q e o y B → S k m y))
      ?_ ?_).2 vb
    · intro k m _ ko me _
      refine ⟨rc_null am_refl,?_⟩
      intro _
      have ak : IntrinsicSum Q a k a := (rc_add_zero w ko).mpr am_refl
      exact ⟨a,a,a,p,i,(law.reversible.toProbeSum.zero (ra_origin w) a).2,ak,ak,
        bp,hi,ip,abc_word_start ko me⟩
    rintro k L m _ N _ g P' h _ _ y _ r ⟨hy,old⟩ kL hg _ gp pm _ dig _ _ yh
    obtain ⟨hh,F,K,bF,bK,_,gK⟩ := abc_digits_range w hB eB dig
    refine ⟨count_add w hy hh yh,?_⟩
    intro rB
    obtain ⟨yB,hb⟩ := abc_slot_split w hB hy hh yh rB
    obtain ⟨A,C,E,T,J,ay,Ak,Ck,bT,hJ,JT,prev⟩ := old yB
    obtain ⟨H,he⟩ := plus h e
    obtain ⟨A',Ah⟩ := plus A h
    obtain ⟨C',CH⟩ := plus C H
    obtain ⟨R,EH⟩ := plus E H
    obtain ⟨E',Re⟩ := plus R e
    have ar := az_rotate w ay yh Ah
    have AL := raq_medial w Ak he Ah kL CH
    have kC := az_rotate w (an_swap w Ck) CH EH
    have CL := az_rotate w (an_swap w kC) kL Re
    have power := rpow_succ bF he bK
    have hK := abc_power_count w hB power
    obtain ⟨U,hU,KT⟩ := cd_mul w hK (abc_power_count w hB bT)
    obtain ⟨V,_,BU⟩ := cd_mul w hB hU
    have bU := rpow_add w power bT (an_swap w EH) KT
    obtain ⟨Z,hZ,put,ZU⟩ := abc_append w hK hJ hg JT gK KT
    obtain ⟨Y,hY,tag,YV⟩ := abc_append w hB hZ hh ZU hb BU
    exact ⟨A',C',E',V,Y,ar,AL,CL,rpow_succ bU Re BU,hY,YV,
      abc_word_step prev kL gp pm bF bK put tag⟩
  obtain ⟨A,C,E,T,J,ay,Ak,Ck,bT,hJ,⟨g,hg,ng,Jg⟩,word⟩ := build
  have Ab := law.single ay av
  have Cc := law.single ((ag_rows w Ab am_refl am_refl).mp Ak) bl
  have Ed := law.single ((ag_rows w Cc am_refl am_refl).mp Ck) cl
  have Tt := rpow_congr w bT bt am_refl Ed
  exact ⟨J,hJ,⟨g,hg,ng,(ag_rows w am_refl am_refl Tt).mp Jg⟩,word⟩

#print axioms abc_word_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
