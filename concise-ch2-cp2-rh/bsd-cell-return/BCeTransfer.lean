import BCeGate
import BCeTally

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

/-- Transfer each marked hit along its actual rational pair. Distinct
    source cells cannot meet at the destination, even for a larger box. -/
theorem bce_transfer (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hs : rc_count Q e o s) (hq : CountPrime Q e o q) (room : BCeWide Q e o s q)
    (inside : ∀ x y, F x y → BCeIn Q e o r x y)
    (into : ∀ x y, F x y → BCeIn Q e o s x y ∧ H x y)
    (left : BCeTally Q e o A B p F a) (right : BCeTally Q e o A B q H b) :
    Within Q e o a b := by
  obtain ⟨m,_,pp,source⟩ := left
  obtain ⟨l,_,qq,target⟩ := right
  let link := fun i j => ∃ x y, F x y ∧ BVCell Q e o p x y i ∧ BVCell Q e o q x y j
  refine bcv_inject (R:=link) w source target ?_ ?_
  · rintro i ⟨_,_,_,hit,x,y,xy,cell⟩
    have pt := (bce_hit w hr ar br hp wide (inside x y xy) cell).mp hit
    obtain ⟨pair,mark⟩ := into x y xy
    obtain ⟨j,hj,nj,jl,other⟩ := bce_seen w hq room qq pair
    refine ⟨j,hj,nj,jl,?_,x,y,xy,cell,other⟩
    intro v jv
    have here := bv_cell_move w other am_refl am_refl jv
    exact ⟨bv_hit w (be_integer w ar) (be_integer w br) hq pt here,x,y,mark,here⟩
  rintro i j c d _ _ ⟨x,y,xy,one,two⟩ ⟨u,v,uv,three,four⟩ cd
  obtain ⟨xu,yv⟩ := bce_same w hq hs room (into x y xy).1 (into u v uv).1
    (bv_cell_move w two am_refl am_refl cd) four
  exact bv_cell_same w hp pp (bv_cell_move w one xu yv am_refl) three

/-- The detected count is positive precisely when the box contains
    an actual point meeting the denominator test. -/
theorem bce_live (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (tally : BCeTally Q e o A B p (BCeGate Q e o n r) l) :
    ¬ SameRow Q l o ↔ ∃ x y, BCeGate Q e o n r x y ∧ BUPoint Q e o A B x y := by
  obtain ⟨m,s,pp,read⟩ := tally
  constructor
  · intro live
    obtain ⟨t,_,_,_,hit,x,y,pair,cell⟩ := (bt_pick w read).resolve_left live
    exact ⟨x,y,pair,(bce_hit w hr ar br hp wide pair.1 cell).mp hit⟩
  rintro ⟨x,y,pair,pt⟩
  obtain ⟨t,ht,nt,tm,cell⟩ := bce_seen w hp wide pp pair.1
  refine bcv_live w read ht nt tm ?_
  intro a ta
  have here := bv_cell_move w cell am_refl am_refl ta
  exact ⟨bv_hit w (be_integer w ar) (be_integer w br) hp pt here,x,y,pair,here⟩

#print axioms bce_transfer
#print axioms bce_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
