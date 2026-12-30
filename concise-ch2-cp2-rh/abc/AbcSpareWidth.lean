import AbcCensusLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d h i k l p q u : X}

/-- Write l = 10 + G. The difference between the height width and
    the width before the last place is Gl. Since Gl ≥ 2l and l ≥ 2,
    reserving two places leaves at least l. -/
theorem abc_spare_grows (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (twelve : AbcWideLength Q e o l)
    (ll : IntrinsicSum Q l l i) (il : IntrinsicSum Q i l q)
    (square : am_mul Q e o l l p) (span : AbcSpan Q e o l p q h u d k) :
    ∃ v j, rc_count Q e o v ∧ (¬ SameRow Q v o) ∧ Within Q e o l v ∧
      IntrinsicSum Q k v j ∧ IntrinsicSum Q j e h := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hu := (abc_saving_width w hl twelve ll il square span).1
  obtain ⟨A,C,E,F,G,two,three,five,ten,FG,eG⟩ := twelve
  obtain ⟨_,a,t,I,J,z,pp,ap,pq,tt,lI,II,dJ,ze⟩ := span
  have ah := (ag_rows w am_refl am_refl (am_rev hu)).mp ap
  have hA := rc_succ (count_one w) two
  have hC := rc_succ hA three
  have hE := count_add w hC hA five
  have hF := count_add w hE hE ten
  have AI := (ri_double w two).mpr lI
  have Il := (ag_rows w (law.single ll lI) am_refl am_refl).mp il
  obtain ⟨c,_,Cc⟩ := cd_mul w hC hl
  have Cq := am_move w Cc am_refl am_refl (law.single (ad_right w law three AI am_one_left Cc) Il)
  obtain ⟨b,_,Eb⟩ := cd_mul w hE hl
  obtain ⟨r,_,Fr⟩ := cd_mul w hF hl
  have qI := ad_right w law five Cq AI Eb
  obtain ⟨s,qq⟩ := plus q q
  have sJ := raq_medial w qI qI qq II (ad_right w law ten Eb Eb Fr)
  have ar := az_rotate w (raq_medial w pq pq pp qq tt) sJ dJ
  obtain ⟨m,hm,nm,em⟩ := eG
  obtain ⟨n,hn,ne⟩ := (rc_cases hm).resolve_left nm
  have AG : Within Q e o A G := ⟨n,hn,an_swap w (az_rotate w ne two (an_swap w em))⟩
  have Gl : Within Q e o G l := ⟨F,hF,an_swap w FG⟩
  obtain ⟨R,hR,AR⟩ := within_trans w AG Gl
  obtain ⟨y,_,Gy⟩ := cd_mul w (count_add w (count_one w) hm em) hl
  have ry := ad_right w law FG Fr Gy square
  have yz := az_rotate w (an_swap w ry) (an_swap w ar) (an_swap w ah)
  obtain ⟨N,hN,IN⟩ := abc_mul_mono w hA hl AG (abc_within_self w l) AI Gy
  obtain ⟨L,lN⟩ := plus l N
  obtain ⟨v,RL⟩ := plus R L
  have lv := within_trans w (show Within Q e o l L from ⟨N,hN,lN⟩)
    ⟨R,hR,an_swap w RL⟩
  have nv : ¬ SameRow Q v o := fun vo =>
    read_no_back w (show Smaller Q e o e G from ⟨m,hm,nm,em⟩)
      (within_trans w (within_trans w Gl lv) ⟨e,count_one w,an_swap w ((rc_add_zero w vo).mpr am_refl)⟩)
  have Av := az_rotate w AR RL (az_rotate w lI lN IN)
  obtain ⟨V,ve⟩ := plus v e
  obtain ⟨j,kv⟩ := plus k v
  have eV := az_rotate w two (an_swap w ve) Av
  have Vk := az_rotate w (an_swap w eV) (an_swap w ze) yz
  exact ⟨v,j,count_add w hR (count_add w hl hN lN) RL,nv,lv,kv,
    (rc_add_step w ve kv).mp (an_swap w Vk)⟩

#print axioms abc_spare_grows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
