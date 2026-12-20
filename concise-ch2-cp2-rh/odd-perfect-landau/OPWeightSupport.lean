import OPExactBase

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

/-- Each prime in the accumulated product is the length of
    a contributing block whose base divides the endpoint. -/
theorem op_weight_support (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (scan : OPWeightScan Q e o r x d u) :
    rc_count Q e o d ∧
    ∀ s, CountPrime Q e o s → CountDvd Q e o s d →
      ∃ q j y h b l, CountPrime Q e o q ∧ CountDvd Q e o q x ∧
        rpow_at Q e o q j y ∧ DivisorRead Q e o y h b ∧ SameRow Q b r ∧
        IntrinsicSum Q j e l ∧ SameRow Q l s := by
  refine scan (fun z g _ => rc_count Q e o g ∧
    ∀ s, CountPrime Q e o s → CountDvd Q e o s g →
      ∃ q j y h b l, CountPrime Q e o q ∧ CountDvd Q e o q z ∧
        rpow_at Q e o q j y ∧ DivisorRead Q e o y h b ∧ SameRow Q b r ∧
        IntrinsicSum Q j e l ∧ SameRow Q l s) ?_ ?_ ?_
  · intro z ze
    refine ⟨count_one w,?_⟩
    rintro s hs ⟨k,hk,sk⟩
    exact (hs.2.2.1 (factor_one w hs.1 hk sk).1).elim
  · rintro z m q j b g v ⟨_,_,hm,_,y,_,_,power,ym⟩ _ ⟨hg,ih⟩
    refine ⟨hg,?_⟩
    intro s hs sg
    obtain ⟨p,k,y',h',b',l',hp,pm,pk,read,br,ke,ls⟩ := ih s hs sg
    exact ⟨p,k,y',h',b',l',hp,cd_trans w pm ⟨y,(count_read_counts w power.2).1,
      aq_comm w ym (cd_axis w hm)⟩,pk,read,br,ke,ls⟩
  rintro z m q j b g v l h a i n p c ⟨hq,nj,hm,_,y,f',full,power,ym⟩ br
    ⟨hg,ih⟩ _ _ je _ hg' _ _ _
  have hh := op_exact_length w hq full power hr br je
  refine ⟨count_mul w hh.1 hg hg',?_⟩
  intro s hs si
  rcases count_euclid w hs hh.1 hg hg' si with ⟨k,hk,sk⟩|sg
  · have ke := (hh.2.2.2 s k hs.1 hk sk).resolve_left hs.2.2.1
    have same := am_congr w sk (am_one_right w (cd_axis w hs.1)) am_refl ke
    have qy := (multiplicity_support w hq ((multiplicity_power w hq full q).1 am_refl)).mpr nj
    exact ⟨q,j,y,f',b,h,hq,cd_trans w qy ⟨m,hm,ym⟩,full,power,br,je,same⟩
  obtain ⟨q',k,y',h',b',l',hp,pm,pk,read,b'r,ke,ls⟩ := ih s hs sg
  exact ⟨q',k,y',h',b',l',hp,cd_trans w pm ⟨y,(count_read_counts w power.2).1,
    aq_comm w ym (cd_axis w hm)⟩,pk,read,b'r,ke,ls⟩

#print axioms op_weight_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
