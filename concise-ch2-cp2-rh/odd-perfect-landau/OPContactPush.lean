import OPContactCut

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


variable {S R B : X → Prop}

/-- Remove one prime witness from any proposed positive count.
    The quotient still meets every other mark. -/
theorem op_contact_push (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (sp : S p) (rd : OPNestRead Q e o d b p q)
    (drop : ∀ a, R a ↔ S a ∧ ¬ SameRow Q a p)
    (apart : ∀ a r, R a → OPNestRead Q e o d b a r → CountCoprime Q e o q r)
    (hc : CountPrime Q e o c) (cq : CountDvd Q e o c q)
    (least : ∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r)
    (tail : OPContactMinimum Q e o d b R m) (cm : am_mul Q e o c m x) :
    OPContactMinimum Q e o d b S x := by
  refine ⟨count_mul w hc.1 tail.1 cm,aq_live w cm hc.2.1 tail.2.1,?_,?_⟩
  · intro a r sa ar
    rcases hs_row_cases w a p with eq|diff
    · exact ⟨c,hc,cd_move w cq am_refl (op_nest_same w two (am_rev eq) rd ar),m,tail.1,cm⟩
    obtain ⟨g,hg,gr,gm⟩ := tail.2.2.1 a r ((drop a).mpr ⟨sa,diff⟩) ar
    exact ⟨g,hg,gr,cd_trans w gm ⟨c,hc.1,aq_comm w cm (cd_axis w tail.1)⟩⟩
  intro z _ nz hit
  obtain ⟨g,hg,gq,t,ht,gt⟩ := hit p q sp rd
  have nt : ¬ SameRow Q t o := fun to' => nz ((am_zero w gt).mpr (.inr to'))
  have step := op_contact_cut w drop apart hit hg gq ht gt
  exact op_mul_limits w hg.1 tail.1 (least g hg gq) (tail.2.2.2 t ht nt step) cm gt

/-- The newly chosen prime cannot repeat a prime from another row. -/
theorem op_contact_insert (w : rw_marked Q e o f M D P)
    (sp : S p) (rd : OPNestRead Q e o d b p q)
    (drop : ∀ a, R a ↔ S a ∧ ¬ SameRow Q a p)
    (apart : ∀ a r, R a → OPNestRead Q e o d b a r → CountCoprime Q e o q r)
    (hc : CountPrime Q e o c) (cq : CountDvd Q e o c q)
    (least : ∀ r, CountPrime Q e o r → CountDvd Q e o r q → Within Q e o c r)
    (prod : OPRowProduct Q e o B i m) (all : ∀ r, B r → OPContactFactor Q e o d b R r)
    (ij : IntrinsicSum Q i e j) (cm : am_mul Q e o c m x) :
    ∃ U, OPRowProduct Q e o U j x ∧ ∀ r, U r → OPContactFactor Q e o d b S r := by
  refine op_crowd_insert (A := OPContactFactor Q e o d b S) prod hc.1
    ⟨hc,p,q,sp,rd,cq,least⟩ ?_ ij cm
  intro r br
  obtain ⟨hr,a,t,ra,at',rt,first⟩ := all r br
  exact ⟨⟨hr,a,t,((drop a).mp ra).1,at',rt,first⟩,fun eq =>
    hr.2.2.1 (apart a t ra at' r hr.1 (cd_move w cq (am_rev eq) am_refl) rt)⟩

#print axioms op_contact_push
#print axioms op_contact_insert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
