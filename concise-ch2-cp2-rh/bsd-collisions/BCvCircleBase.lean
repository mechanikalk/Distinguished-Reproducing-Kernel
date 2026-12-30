import BCvConic
import BCvTest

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


/-- A pair of squared ordinates whose sum represents E at p. -/
def BCvCircle (Q : X → X → Prop) (e o E p x y : X) : Prop :=
  ∃ a b c, am_mul Q e o x x a ∧ am_mul Q e o y y b ∧
    IntrinsicSum Q a b c ∧ BVAt Q e o p c E

/-- The original division grid with the joint square test. -/
def BCvRing (Q : X → X → Prop) (e o E p i : X) : Prop :=
  ∃ x y, BQCell Q e o p i x y ∧ BCvCircle Q e o E p x y

theorem bcv_circle_move (w : rw_marked Q e o f M D P)
    (hit : BCvCircle Q e o E p x y) (xu : SameRow Q x u) (yv : SameRow Q y v) :
    BCvCircle Q e o E p u v := by
  obtain ⟨a,b,c,xx,yy,ab,at'⟩ := hit
  exact ⟨a,b,c,am_move w xx xu xu am_refl,am_move w yy yv yv am_refl,ab,at'⟩

theorem bcv_circle_read (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hE : Whole Q e o E) (hm : rc_count Q e o m) :
    ∃ c s, CountRead Q e o (BCvRing Q e o E p) m c s := by
  refine count_read_exists w ?_ hm
  intro i hi
  rcases rc_cases hi with io|⟨l,hl,li⟩
  · refine .inr ?_
    rintro ⟨_,_,⟨_,ai,div⟩,_⟩
    exact roc_live w (residue_count w hp.1 div) ai io
  obtain ⟨y,x,div⟩ := residue_exists w hl hp.1 hp.2.1
  have cell : BQCell Q e o p i x y := ⟨l,li,div⟩
  obtain ⟨a,ha,xx⟩ := cd_mul w div.2.1 div.2.1
  obtain ⟨b,hb,yy⟩ := cd_mul w div.1 div.1
  have grp := an_group w
  obtain ⟨c,ab⟩ := grp.reversible.toProbeSum.total a b
  obtain ⟨z,ez⟩ := grp.reversible.onto E c
  have hz := bpo_diff w (.inl (count_add w ha hb ab)) hE (an_swap w ez)
  rcases bcv_decide w hp hz with hit|miss
  · exact .inl ⟨x,y,cell,a,b,c,xx,yy,ab,z,ez,hit⟩
  refine .inr ?_
  rintro ⟨u,v,other,pair⟩
  obtain ⟨ux,vy⟩ := bq_cell_unique w hp.1 other cell am_refl
  obtain ⟨r,s,t,xr,ys,rs,te⟩ := bcv_circle_move w pair ux vy
  have tc := grp.single ((ag_rows w (am_congr w xr xx am_refl am_refl)
    (am_congr w ys yy am_refl am_refl) am_refl).mp rs) ab
  obtain ⟨q,eq,d,g,k,hd,pd,hg,dq,pg⟩ := bv_at_move w te tc am_refl
  exact miss ⟨d,g,k,hd,pd,hg,am_move w dq am_refl (grp.cancel eq ez am_refl) am_refl,pg⟩

#print axioms BCvCircle
#print axioms BCvRing
#print axioms bcv_circle_move
#print axioms bcv_circle_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
