import AbcBucketSparse
import AbcCeilingTransfer
import AbcEnlarge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The exponent of the first comparison gives m = v + 5. Its
    eventual threshold precedes the choice of the mass exponent k. -/
theorem abc_first_ceiling (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) :
    ∃ A T J m Z, IntrinsicSum Q e e A ∧ IntrinsicSum Q A e T ∧ IntrinsicSum Q T A J ∧
      IntrinsicSum Q v J m ∧ rc_count Q e o m ∧ rc_count Q e o Z ∧ Smaller Q e o e Z ∧
      ∀ C, rc_count Q e o C → Smaller Q e o Z C →
        ∃ W, rc_count Q e o W ∧ Smaller Q e o W C ∧
          AbcAtMost Q e o W (AbcCeilingLight Q e o m v e C) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨A,two⟩ := plus e e
  obtain ⟨T,three⟩ := plus A e
  obtain ⟨J,five⟩ := plus T A
  obtain ⟨m,vJ⟩ := plus v J
  have hA := rc_succ (count_one w) two
  have hT := rc_succ hA three
  have hJ := count_add w hT hA five
  have hm := count_add w hv hJ vJ
  have idx : AbcBucketIndices Q e o e v m v J :=
    ⟨A,T,J,T,e,v,two,three,five,am_one_right w (cd_axis w hT),an_swap w three,
      am_one_left,vJ,am_one_left,vJ,count_one w,abc_within_self w e⟩
  obtain ⟨z,hz,nz,all⟩ := abc_bucket_sparse w (count_one w) (am_one_live w) hv hm
    (abc_add_live w hv hJ nv vJ) hv idx e (count_one w)
  obtain ⟨Z,ze⟩ := plus z e
  refine ⟨A,T,J,m,Z,two,three,five,vJ,hm,rc_succ hz ze,⟨z,hz,nz,an_swap w ze⟩,?_⟩
  intro C hC ZC
  obtain ⟨W,G,hW,_,eW,⟨g,hg,ng,Gg⟩,cap⟩ := all C hC (abc_slot_split w hC hz (count_one w) ze ZC).1
  have GW := am_congr w eW am_one_left am_refl am_refl
  exact ⟨W,hW,⟨g,hg,ng,(ag_rows w GW am_refl am_refl).mp Gg⟩,cap⟩

/-- The same Y threshold works at every k. T = Y^k is the new
    comparison height. Choose the least C satisfying T^m ≤ C^v. -/
theorem abc_all_ceiling (w : rw_marked Q e o f M D P) {Y Z : X}
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (hm : rc_count Q e o m) (vm : Within Q e o v m)
    (hZ : rc_count Q e o Z) (eZ : Smaller Q e o e Z)
    (bound : ∀ C, rc_count Q e o C → Smaller Q e o Z C →
      ∃ W, rc_count Q e o W ∧ Smaller Q e o W C ∧
        AbcAtMost Q e o W (AbcCeilingLight Q e o m v e C))
    (hY : rc_count Q e o Y) (zy : Smaller Q e o Z Y)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ W G T U, rc_count Q e o W ∧ rpow_at Q e o W v G ∧ rpow_at Q e o Y k T ∧
      rpow_at Q e o T m U ∧ Smaller Q e o G U ∧
      AbcAtMost Q e o W (AbcCeilingMass Q e o k Y) := by
  obtain ⟨g,hg,ng,eg⟩ := eZ
  have nY := abc_digits_base_live w (abc_slot_split w hY (count_one w) hg eg zy).1
  obtain ⟨T,yk,hT,_⟩ := abc_power w hY nY hk
  have yt := abc_radix_bound w nk hY nY yk
  have ZT := (abc_order w hT hZ).resolve_left fun tz => read_no_back w zy (within_trans w yt tz)
  obtain ⟨C,U,V,hC,zc,tC,tm,cv,uv,stop⟩ := abc_enlarge w hT hv nv hm vm hZ ⟨g,hg,ng,eg⟩ ZT
  obtain ⟨W,hW,wc,cap⟩ := bound C hC zc
  obtain ⟨G,wv,GU⟩ := stop W hW wc
  exact ⟨W,G,T,U,hW,wv,yk,tm,GU,abc_fewer cap
    (fun _ _ _ => abc_ceiling_transfer w nk hY nY hC yk tC tm cv uv)⟩

#print axioms abc_first_ceiling
#print axioms abc_all_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
