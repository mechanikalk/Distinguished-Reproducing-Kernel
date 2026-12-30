import RHCutSum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

theorem cut_valid (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (sum : CutSum Q e o K k j n s) :
    rc_count Q e o n ∧ ro_real_square Q e o s := by
  refine cut_induct sum (fun x y => rc_count Q e o x ∧ ro_real_square Q e o y)
    (fun _ _ xo yo => ⟨rc_null xo,ro_transport w ro_zero (am_rev yo)⟩) ?_
  intro x y a b c t cx _ ih xy read term add
  have py := ro_rise w (roc_nonnegative w cx) (ro_unit w) xy
  have cy := rc_succ cx xy
  exact ⟨cy,ro_add w ih.2 (cut_bound w kval cy py read term).1 add⟩

/-- A section is determined up to row agreement at its endpoint,
    independently of names at every earlier stage. -/
theorem cut_unique (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (first : CutSum Q e o K k j n s)
    (last : CutSum Q e o K k j m t) (same : SameRow Q n m) : SameRow Q s t := by
  refine cut_induct first (fun x a => ∀ y b, CutSum Q e o K k j y b →
    SameRow Q x y → SameRow Q a b) ?_ ?_ m t last same
  · intro x a xo ao y b other xy
    rcases cut_cases other with ⟨_,bo⟩|⟨_,_,_,_,cz,_,zy,_⟩
    · exact am_trans ao (am_rev bo)
    exact False.elim (roc_live w cz zy (am_trans (am_rev xy) xo))
  intro x y a b c v cx _ ih xy read term add z u other yz
  rcases cut_cases other with ⟨zo,_⟩|⟨X',A,B,C,_,prev,step,read',term',add'⟩
  · exact False.elim (roc_live w cx xy (am_trans yz zo))
  have before := ih X' A prev (rc_injective w xy step yz)
  have cc := ac_compact_unique w ((ac_move w yz yz am_refl).1 ((kval y y c).mp read))
    ((kval z z C).mp read')
  have bb := cut_weight_unique w kval term term' cc
  exact (an_group w).single ((ag_rows w before bb am_refl).mp add) add'

/-- Split any successor section at any given name of the preceding sum. -/
theorem cut_successor (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (prev : CutSum Q e o K k j n s)
    (last : CutSum Q e o K k j m t) (nm : IntrinsicSum Q n e m) :
    ∃ b c, K m m c ∧ CutWeight Q e o K k j c b ∧ IntrinsicSum Q s b t := by
  rcases cut_cases last with ⟨mo,_⟩|⟨x,_,b,c,_,prior,xm,read,term,add⟩
  · exact False.elim (roc_live w (cut_valid w kval prev).1 nm mo)
  have same := cut_unique w kval prior prev (rc_injective w xm nm am_refl)
  exact ⟨b,c,read,term,(ag_rows w same am_refl am_refl).mp add⟩

#print axioms cut_valid
#print axioms cut_unique
#print axioms cut_successor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
