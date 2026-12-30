import BLSupply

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- Compare products at matched spacings on matched input rows, with
    only the indicated two weights required to agree. -/
theorem bl_match (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (mi : SameRow Q m i) (nj : SameRow Q n j)
    (eq : ∀ a b, G m a → H i b → SameRow Q a b)
    (left : BLTerm Q e o F G m n u) (right : BLTerm Q e o F H i j v) :
    SameRow Q u v := by
  obtain ⟨x,a,g,xn,xa⟩ := left
  obtain ⟨y,b,h,yj,yb⟩ := right
  have atJ : BKStride Q e o F m j b := by
    rcases yj with ⟨d,hd,id',db⟩|⟨no,bo⟩
    · exact .inl ⟨d,hd,am_move w id' (am_rev mi) am_refl am_refl,db⟩
    exact .inr ⟨fun hit => no (cd_move w hit mi am_refl),bo⟩
  exact am_congr w xa yb (eq _ _ g h) ((bk_stride w data hm nm).2.2 n j a b hn nn nj xn atJ)

theorem bl_single (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nx : SameRow Q n x)
    (left : BLWeight Q e o F n u) (right : BLWeight Q e o F x v) : SameRow Q u v := by
  refine row_count_descent w (fun m => ∀ x u v, ¬ SameRow Q m o → SameRow Q m x →
    BLWeight Q e o F m u → BLWeight Q e o F x v → SameRow Q u v) ?_ hn x u v nn nx left right
  intro m hm ih y r t nm my l h
  obtain ⟨a,s,_,am,scan,sr⟩ := bl_last l
  obtain ⟨b,k,_,by',other,kt⟩ := bl_last h
  have sk : SameRow Q s k := by
    refine bo_prefix w am_refl ?_ scan other (rc_injective w am by' my)
    intro i j p q hi ni ia ij first second
    exact bl_match w data hi ni hm nm ij my
      (fun _ _ => ih i hi (bl_before w ia am) j _ _ ni ij) first second
  exact (an_group w).cancel ((ag_rows w sk am_refl am_refl).mp sr) kt my

theorem bl_data (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    BOData Q e o (BLWeight Q e o F) := by
  refine ⟨?_,?_,fun _ _ _ _ hx nx => bl_single w data hx nx⟩
  · intro x hx nx
    obtain ⟨v,got,_⟩ := bl_supply w data hx nx
    exact ⟨v,got⟩
  intro x u hx nx read
  obtain ⟨v,got,hv⟩ := bl_supply w data hx nx
  exact bo_whole w hv (bl_single w data hx nx am_refl got read)

#print axioms bl_match
#print axioms bl_single
#print axioms bl_data
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
