import BXwGain
import BXwBound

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

/-- One cutoff for the entire input box. No decision about membership
    in C is used to construct the cutoff or the maximal grid. -/
theorem bxw_grid (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (old : BUClosed Q e o A B C)
    (prime : CountPrime Q e o d) (poles : BUClosed Q e o A B (BPoFamily Q e o A B d d))
    (reps : BVList Q e o A B k I) (order : BPoOrder Q e o A B C I)
    (centers : ∀ x t, I x t → BPoAt Q e o d d x ∧ ¬ C x ∧
      BUSpan Q e o A B C y x ∧ ¬ BUSpan Q e o A B C x y)
    (hs : rc_count Q e o s) :
    BVOutside Q e o (fun p => BXwGrid Q e o A B h d k s p y C I) := by
  obtain ⟨q,hq,aq,bq,sq,seen,side⟩ := bxw_bound w hA hB mask nh prime reps hs
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine bv_map (bv_join w (bv_keep hh nh) (bce_wide w hq)) ?_
  rintro p hp ⟨ph,wide⟩
  have room : BHwFits Q e o A B p q := ⟨aq,bq,wide⟩
  obtain ⟨r,top⟩ := (bhw_max w hA hB hp.1).resolve_right (fun no => no q hq room)
  have qr := top.2.2 q hq room
  have sr := within_trans w sq qr
  obtain ⟨l,common⟩ := bce_common w top.1 top.2.1.1 top.2.1.2.1 mask nh prime
  refine ⟨ph,r,l,top,sr,.inl ⟨⟨hp,ph⟩,r,top,common⟩,
    fun i G path => ((common.2 p hp ph top.2.1.2.2).2 i G path l).mpr am_refl,?_⟩
  intro i G path a F base obs m u n km au mn
  obtain ⟨U,list,inside,input,cover,all⟩ := bxw_old w mask old top hp ph sr path base obs
  have bound : ∀ x t, I x t → BCeGate Q e o d r x t ∧ ¬ C x :=
    fun x t hit => ⟨⟨bce_extend w qr (seen x t hit),(centers x t hit).1⟩,
      (centers x t hit).2.1⟩
  obtain ⟨V,b,marks,bn,keep,gate,blocks,copies⟩ :=
    bxw_copy w hA hB mask nh old poles list inside input sr order bound
      (fun x t hit v vt z g chord => bce_extend w qr (side x t hit v vt z g chord))
      reps (fun _ _ hit => hit) km au mn
  obtain ⟨bl,gain⟩ := bxw_gain w mask old top hp ph common
    (fun x t hit => (centers x t hit).2.2) marks gate blocks keep cover all
  exact ⟨b,V,bn,bl,gain,U,list,all,cover,blocks,copies⟩

#print axioms bxw_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
