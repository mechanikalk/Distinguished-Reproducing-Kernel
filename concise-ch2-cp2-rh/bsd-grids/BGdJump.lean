import BViReturn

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

/-- Read a signed increment from three consecutive values of one
    table. Both differences use the middle entry itself. -/
def BGdJump (Q : X → X → Prop) (e o : X) (H : X → X → Prop) (p v : X) : Prop :=
  ∃ a b l m r x y, rc_count Q e o a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q b e p ∧
    H a l ∧ H b m ∧ H p r ∧
    IntrinsicSum Q l x m ∧ IntrinsicSum Q m y r ∧ IntrinsicSum Q x v y

/-- No agreement at any other endpoints is required. -/
theorem bgd_jump (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p) (gp : G p u) :
    BGdJump Q e o (BOTotal Q e o G) p v ↔ SameRow Q u v := by
  have grp := an_group w
  have empty : rc_count Q e o o := rc_null am_refl
  have sums := bo_sum_data w data
  obtain ⟨y,py⟩ := bo_exists w data empty hp.1
  constructor
  · rintro ⟨a,b,l,m,r,i,j,ha,ab,bp,al,bm,pr,li,mj,iv⟩
    have hb := rc_succ ha ab
    obtain ⟨x,bx⟩ := bo_exists w data empty hb
    have ix := grp.cancel li (bk_next w sums ha ab al bx bm) am_refl
    have jy := grp.cancel mj (bk_next w sums hb bp bm py pr) am_refl
    exact grp.cancel (bk_next w data hb bp bx gp py) ((ag_rows w ix am_refl jy).mp iv) am_refl
  intro uv
  obtain ⟨b,hb,bp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nb : ¬ SameRow Q b o :=
    fun bo => hp.2.2.1 (am_rev ((rc_add_zero w bo).mp (an_swap w bp)))
  obtain ⟨a,ha,ab⟩ := (rc_cases hb).resolve_left nb
  obtain ⟨x,bx⟩ := bo_exists w data empty hb
  obtain ⟨l,al⟩ := bo_exists w sums empty ha
  obtain ⟨m,bm⟩ := bo_exists w sums empty hb
  obtain ⟨r,pr⟩ := bo_exists w sums empty hp.1
  exact ⟨a,b,l,m,r,x,y,ha,ab,bp,al,bm,pr,bk_next w sums ha ab al bx bm,
    bk_next w sums hb bp bm py pr,(ag_rows w am_refl uv am_refl).mp (bk_next w data hb bp bx gp py)⟩

#print axioms BGdJump
#print axioms bgd_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
