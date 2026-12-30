import BUlReturn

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

/-- A pair in the box uses one positive clearing for both coordinates.
    Different pairs can use different clearings. -/
def BCeIn (Q : X → X → Prop) (e o r x y : X) : Prop :=
  ∃ d a b, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d r ∧
    am_mul Q e o d x a ∧ am_mul Q e o d y b ∧ Box Q e o a r ∧ Box Q e o b r

theorem bce_box (w : rw_marked Q e o f M D P) (hx : Whole Q e o x) :
    ∃ r, rc_count Q e o r ∧ Box Q e o x r := by
  rcases hx with hx|⟨a,ha,ax⟩
  · exact ⟨x,hx,be_self w hx⟩
  exact ⟨a,ha,a,ha,bo_inside w,.inr ax⟩

theorem bce_extend (w : rw_marked Q e o f M D P)
    (rs : Within Q e o r s) (pair : BCeIn Q e o r x y) : BCeIn Q e o s x y := by
  obtain ⟨d,a,b,hd,nd,dr,dx,dy,ar,br⟩ := pair
  exact ⟨d,a,b,hd,nd,within_trans w dr rs,dx,dy,be_extent w rs ar,be_extent w rs br⟩

theorem bce_move (w : rw_marked Q e o f M D P) (pair : BCeIn Q e o r x y)
    (xu : SameRow Q x u) (yv : SameRow Q y v) : BCeIn Q e o r u v := by
  obtain ⟨d,a,b,hd,nd,dr,dx,dy,ar,br⟩ := pair
  exact ⟨d,a,b,hd,nd,dr,am_move w dx am_refl xu am_refl,am_move w dy am_refl yv am_refl,ar,br⟩

theorem bce_clear (w : rw_marked Q e o f M D P)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    ∃ r, rc_count Q e o r ∧ BCeIn Q e o r x y := by
  obtain ⟨c,u,hc,nc,hu,cx⟩ := hx
  obtain ⟨l,v,hl,nl,hv,ly⟩ := hy
  obtain ⟨d,hd,cl⟩ := cd_mul w hc hl
  obtain ⟨a,lu,_⟩ := am_total w (cd_axis w hl) u
  obtain ⟨b,cv,_⟩ := am_total w (cd_axis w hc) v
  obtain ⟨i,hi,ai⟩ := bce_box w (whole_mul w (.inl hl) hu lu)
  obtain ⟨j,hj,bj⟩ := bce_box w (whole_mul w (.inl hc) hv cv)
  obtain ⟨s,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨r,sd⟩ := (an_group w).reversible.toProbeSum.total s d
  have hs := count_add w hi hj ij
  have sr : Within Q e o s r := ⟨d,hd,sd⟩
  exact ⟨r,count_add w hs hd sd,d,a,b,hd,aq_live w cl nc nl,⟨s,hs,an_swap w sd⟩,
    am_compose w (aq_comm w cl (cd_axis w hl)) cx lu,am_compose w cl ly cv,
    be_extent w (within_trans w ⟨j,hj,ij⟩ sr) ai,
    be_extent w (within_trans w ⟨i,hi,an_swap w ij⟩ sr) bj⟩

#print axioms BCeIn
#print axioms bce_box
#print axioms bce_extend
#print axioms bce_move
#print axioms bce_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
