import BMvBase
import BMvForward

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

/-- The old estimate on the unaltered coefficient supplies a single
    cutoff in n/p for every retained prime, at the actual depth. -/
theorem bmv_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (fades : BOFades Q e o (BUCoeff Q e o A B h) i) :
    BMvAll Q e o A B h i := by
  obtain ⟨G,path,thin⟩ := fades
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  intro k hk nk
  obtain ⟨b,hb,all⟩ := bmv_forward w data thin hk nk
  refine ⟨b,hb,?_⟩
  intro p g H n x hp keep ph right
  obtain ⟨a,_,ha,box,out,rel⟩ := bmv_filter w hA hB mask path hp keep ph right
  exact all p a H n x hp ha box out rel

/-- A fixed prime is enough in this direction. It can be chosen
    after excluding any prescribed finite support. -/
theorem bmv_some (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) (hi : rc_count Q e o i)
    (all : BMvAll Q e o A B h i) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BMvSome Q e o A B h i t := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨p,_,hp,_,pt,keep⟩ := bv_witness w (bv_join w (bv_keep ht nt) (bv_keep hh nh))
  obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
  obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o A B g) hi
  have out := (bo_layer w (bu_data w (bu_law w hA hB hg)) right).2
  intro k hk nk b hb
  obtain ⟨a,ha,low⟩ := all k hk nk
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨m,hm,pc⟩ := cd_mul w hp.1 (count_add w ha hb ab)
  refine ⟨m,hm,?_⟩
  intro n hn nn mn
  obtain ⟨x,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  exact ⟨p,g,H,x,hp,pt,fun _ pb =>
    within_trans w (be_mono w hp.1 ⟨a,ha,an_swap w ab⟩ pb pc) mn,ph,right,obs,
    low p g H n x hp keep ph right hn nn (fun _ pa =>
      within_trans w (be_mono w hp.1 ⟨b,hb,ab⟩ pa pc) mn) obs⟩

#print axioms bmv_all
#print axioms bmv_some
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
