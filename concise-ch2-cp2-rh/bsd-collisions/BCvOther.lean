import BCvCircle
import BCvTwo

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

/-- Label the second coordinate by the amount still needed to reach E. -/
def BCvOther (Q : X → X → Prop) (e o E p y t : X) : Prop :=
  ∃ a b, am_mul Q e o y y a ∧ IntrinsicSum Q a b E ∧ BVAt Q e o p b t

theorem bcv_other (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hE : Whole Q e o E) : BCvRange Q e o p (BCvOther Q e o E p) := by
  have grp := an_group w
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨a,ha,yy⟩ := cd_mul w hy hy
    obtain ⟨b,ab⟩ := grp.reversible.onto a E
    have hb := bpo_diff w hE (.inl ha) (an_swap w ab)
    obtain ⟨t,ht,tp,bt⟩ := bv_reduce w hp (count_one w)
      (fun hit => bsp_avoid_unit w e p hp hit hit) hb am_one_left
    exact ⟨t,ht,tp,a,b,yy,ab,bt⟩
  · rintro y t u ht hu tp up ⟨a,b,yy,ab,bt⟩ ⟨c,d,yy',cd,du⟩
    have ac := am_congr w yy yy' am_refl am_refl
    have bd := grp.cancel ((ag_rows w ac am_refl am_refl).mp ab) cd am_refl
    exact bv_unique w hp ht hu tp up (bcv_at_move w bt bd am_refl) du
  rintro x y t u ⟨a,b,xx,ab,bt⟩ xy tu
  exact ⟨a,b,am_move w xx xy xy am_refl,ab,bcv_at_move w bt am_refl tu⟩

theorem bcv_other_row (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (tr : IntrinsicSum Q t r E) (ys : BCvRow Q e o p C (fun y => BCvOther Q e o E p y t)) :
    BCvRow Q e o p C (fun y => BCvRoot Q e o p y r) := by
  intro i y hy yp yi
  refine (ys i y hy yp yi).trans ?_
  constructor
  · rintro ⟨a,b,yy,ab,bt⟩
    exact ⟨a,yy,bv_diff w hp bt (bv_equal w hp am_refl) (an_swap w ab) tr⟩
  rintro ⟨a,yy,ar⟩
  obtain ⟨b,ab⟩ := (an_group w).reversible.onto a E
  exact ⟨a,b,yy,ab,bv_diff w hp ar (bv_equal w hp am_refl) ab (an_swap w tr)⟩

/-- A fixed first square turns the joint test into two prescribed squares. -/
theorem bcv_ring (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t) (tp : Smaller Q e o t p) (tr : IntrinsicSum Q t r E)
    (test : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i m →
      (C i ↔ BCvRing Q e o E p i ∧ BCvOn Q e o p (BCvRoot Q e o p) i t)) :
    BCvTable Q e o p m C (fun x y => BCvRoot Q e o p x t ∧ BCvRoot Q e o p y r) := by
  intro i x y hi ni im cell
  refine (test i hi ni im).trans ?_
  constructor
  · rintro ⟨⟨u,v,other,circle⟩,_,_,l,s,grid,lt⟩
    obtain ⟨ux,vy⟩ := bq_cell_unique w hp.1 other cell am_refl
    obtain ⟨a,b,c,xx,yy,ab,cE⟩ := bcv_circle_move w circle ux vy
    have xt := (bcv_root w hp).2.2 l x t t lt (bq_cell_unique w hp.1 grid cell am_refl).1 am_refl
    obtain ⟨d,xx',dt⟩ := xt
    have at' := bcv_at_move w dt (am_congr w xx' xx am_refl am_refl) am_refl
    exact ⟨⟨a,xx,at'⟩,b,yy,bv_diff w hp at' cE ab tr⟩
  rintro ⟨⟨a,xx,at'⟩,⟨b,yy,br⟩⟩
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨⟨x,y,cell,a,b,c,xx,yy,ab,bv_add w hp at' br ab tr⟩,ht,tp,x,y,cell,a,xx,at'⟩

#print axioms BCvOther
#print axioms bcv_other
#print axioms bcv_other_row
#print axioms bcv_ring
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
