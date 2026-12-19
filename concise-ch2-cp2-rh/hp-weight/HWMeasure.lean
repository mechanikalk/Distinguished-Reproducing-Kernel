import HWPart
import HWGap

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
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U V Y Z N B C : (X × (α → X)) × (X × (α → X))}

theorem hw_rows (w : rw_marked Q e o f M D P) (pair : HTPair Q e o F U V r)
    (rs : SameRow Q r s) : HTPair Q e o F U V s := by
  obtain ⟨_,_,left,right,plus⟩ := pair
  exact ⟨_,_,left,right,(ag_rows w am_refl am_refl rs).mp plus⟩

/-- Read a component against the observation itself. The result is
    its own mass, and it is positive if the original reading is live. -/
theorem hw_read (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rn : HTValid Q e N) (ru : HTValid Q e U)
    (un : HTPair Q e o F U N x) (nx : ¬ SameRow Q x o)
    (part : HWPart Q e o F N U B) (bb : HTPair Q e o F B B r) :
    HTPair Q e o F B N r ∧ ro_positive Q e o r ∧
      ∀ m, HTPair Q e o F U U m → ∃ a l,
        am_star Q e o x l ∧ am_mul Q e o a m l ∧ am_mul Q e o a x r := by
  obtain ⟨a,test⟩ := part.2.1
  obtain ⟨l,nu⟩ := ht_pair_total w idx rn ru
  obtain ⟨_,bu⟩ := ht_pair_total w idx part.1 ru
  obtain ⟨_,bn⟩ := ht_pair_total w idx part.1 rn
  have br := hw_rows w bn (am_rev (hw_test w idx rn ru part test bb bn))
  have ar := test _ rn _ _ un br
  have xl := ht_pair_star w idx un nu
  have mul : ∀ m, HTPair Q e o F U U m → am_mul Q e o a m l :=
    fun _ uu => am_move w (test _ ru _ _ uu bu) am_refl am_refl (part.2.2 _ _ bu nu)
  obtain ⟨_,uu⟩ := ht_pair_total w idx ru ru
  obtain ⟨_,_,left,right,sum⟩ := bb
  refine ⟨br,⟨ro_add w (ht_positive w idx left) (ht_positive w idx right) sum,?_⟩,
    fun _ p => ⟨a,l,xl,mul _ p,ar⟩⟩
  intro zero
  have ao := ((am_zero w ar).mp zero).resolve_right nx
  exact nx ((aq_star_zero w xl).mp ((am_zero w (mul _ uu)).mpr (.inl ao)))

/-- If a measured coefficient paired with the probe reading gives the
    full mass, its product with the component mass is the reading. -/
theorem hw_rule (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rn : HTValid Q e N) (ru : HTValid Q e U)
    (un : HTPair Q e o F U N x) (nx : ¬ SameRow Q x o)
    (uu : HTPair Q e o F U U m) (rt : Aligned Q e t) (tx : ap_value Q e o t x m)
    (value : HWWeight Q e o F N U r) : am_mul Q e o t r x := by
  obtain ⟨B,part,bb⟩ := value
  obtain ⟨a,l,xl,am,ax⟩ := (hw_read w idx rn ru un nx part bb).2.2 m uu
  have nl : ¬ SameRow Q l o := fun lo => nx ((aq_star_zero w xl).mp lo)
  obtain ⟨b,at',_⟩ := am_total w (ad_axis w am) t
  have be := ho_cancel w nl (am_compose w at' (aq_comm w (hr_factor w rt xl tx) rt) am) am_one_left
  obtain ⟨y,tr,_⟩ := am_total w rt r
  have xy := am_congr w (am_compose w (aq_comm w at' rt) ax tr) am_one_left be am_refl
  exact am_move w tr am_refl am_refl xy

/-- Existence is independent of the coefficient. -/
theorem hw_measure (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rn : HTValid Q e N) (ru : HTValid Q e U)
    (un : HTPair Q e o F U N x) (nx : ¬ SameRow Q x o)
    (uu : HTPair Q e o F U U m) (live : ¬ SameRow Q m o) :
    ∃ B r, HWPart Q e o F N U B ∧ HTPair Q e o F B B r ∧ HTPair Q e o F B N r ∧
      ro_positive Q e o r ∧ ∀ C, HWPart Q e o F N U C → HKSame Q e o I C B := by
  obtain ⟨B,part⟩ := hw_part w idx rn ru uu live
  obtain ⟨r,bb⟩ := ht_pair_total w idx part.1 part.1
  obtain ⟨bn,pos,_⟩ := hw_read w idx rn ru un nx part bb
  exact ⟨B,r,part,bb,bn,pos,fun _ other => hw_same w idx rn ru other part⟩

#print axioms hw_rows
#print axioms hw_read
#print axioms hw_rule
#print axioms hw_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
