import BRcForward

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
variable {E₀ : X → Prop}

/-- Deleting all multiples of one prescribed nonunit product before
    any passes preserves the fading test at exactly the same depth. -/
theorem brc_fixed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (prod : BRcProduct Q e o t j u) (nj : ¬ SameRow Q j o) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔
      BOFades Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i := by
  have data := bu_data w (bu_law w hA hB hh)
  obtain ⟨_,hu,_⟩ := brc_data w prod
  have out := bfs_keep w data (bfs_neg (bic_test w hu))
  obtain ⟨x,hx,uu⟩ := cd_mul w hu hu
  obtain ⟨I,rest⟩ := bo_supply (F:=BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) (bo_layer w data path).1
  refine (bfs_thin w data path).trans (Iff.trans ?_ (bfs_thin w out rest).symm)
  constructor
  · intro thin
    refine (be_after w).mpr ?_
    intro k hk nk
    obtain ⟨b,c,hb,hc,all⟩ := brc_forward w hA hB hh hd nd ds gap path thin hk nk
    obtain ⟨v,hv,xc⟩ := cd_mul w hx hc
    obtain ⟨a,ha,late⟩ := bb_middle_after w hb hv
    refine ⟨a,ha,?_⟩
    intro n y hn nn an obs
    obtain ⟨bn,vn,_⟩ := late n an
    exact (all j u n prod nj hn nn bn (.inl (brc_window w hn uu xc vn))).2 I y rest obs
  intro thin
  refine brc_reverse w hA hB hh hd nd ds gap path ?_
  intro k hk nk b hb
  obtain ⟨a,ha,old⟩ := (be_after w).mp thin k hk nk
  obtain ⟨v,hv,xb⟩ := cd_mul w hx hb
  obtain ⟨c,hc,first⟩ := bb_middle_after w ha hu
  obtain ⟨g,hg,last⟩ := bb_middle_after w hc hv
  refine ⟨g,hg,?_⟩
  intro n hn nn gn
  obtain ⟨cn,vn,_⟩ := last n gn
  obtain ⟨an,un,_⟩ := first n cn
  have src := (bo_layer w out rest).2
  obtain ⟨y,obs⟩ := (bo_sum_data w (bo_sum_data w src)).1 n hn nn
  exact ⟨j,u,I,y,prod,nj,un,.inl (brc_window w hn uu xb vn),rest,obs,old n y hn nn an obs⟩

#print axioms brc_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
