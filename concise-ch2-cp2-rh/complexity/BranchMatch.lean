import BranchCoordinates
import BranchThrough

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Starting at any contact, add the perpendicular companion supplied
    by the recovered plane. This keeps the entry and changes the row. -/
theorem branch_second (w : rw_marked Q e o f M D P) (ee : Q e e) (xt : Q x t) :
    ∃ u, Q x u ∧ ¬ SameRow Q t u := by
  obtain ⟨n,xx,_⟩ := ap_total w x x
  have live : ¬ SameRow Q n o := fun h =>
    (ra_origin w) t (((ah_anisotropic w xx).mp h t).mp xt)
  obtain ⟨v,⟨_,_,vv,xv⟩,_,_⟩ := frame_complete w xx live
  have group := an_group w
  have sum := group.reversible.toProbeSum
  have zero := sum.zero (ra_origin w)
  obtain ⟨u,tv⟩ := sum.total t v
  have xu := ah_add_right w ((branch_entry w ee x t).mp xt) xv tv (zero e).2
  exact ⟨u,(branch_entry w ee x u).mpr xu,fun h =>
    live ((ah_anisotropic w vv).mpr (group.cancel tv (zero t).2 (am_rev h)))⟩

/-- Every positive contact permits another candidate. Any two
    row-distinct positive contacts determine the entire matching row. -/
theorem branch_match (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (x : X) :
    ((∀ i, ¬ R x i) ∧ (∀ y, (∀ i, R x i ↔ Q y i) ↔ Origin Q y)) ∨
    ((∃ s, R x s) ∧
      (∀ s, R x s → (∃ t, R x t ∧ ¬ SameRow Q s t) ∧
        ∃ z, Q z s ∧ ¬ (∀ i, R x i ↔ Q z i)) ∧
      ∀ s t, R x s → R x t → ¬ SameRow Q s t →
        (∀ z, (∀ i, R x i ↔ Q z i) ↔ Q s z ∧ Q t z) ∧
        (∀ S, SameViews Q S → ∀ i, ReadThrough Q R S x i ↔
          ∃ z, Q s z ∧ Q t z ∧ S z i) ∧
        ∃ p a v, (∃ b, ap_value Q e o s p b ∧ ap_value Q e o t p b) ∧
          (∀ i b, ap_value Q e o s i b → ap_value Q e o t i b → ap_value Q e o p i b) ∧
          ap_value Q e o p p a ∧ ¬ SameRow Q a o ∧ am_mul Q e o a v p ∧
          (∀ i, R x i ↔ Q v i) ∧
          ∀ S, SameViews Q S → ∀ i, ReadThrough Q R S x i ↔ S v i) := by
  obtain ⟨y,xy,only,use⟩ := branch_row r x
  rcases ag_classify w y with blank|⟨s,ys⟩
  · have silent := fun i h => blank i ((xy i).mp h)
    exact .inl ⟨silent,fun z => ⟨fun h i zi => silent i ((h i).mpr zi),
      fun empty i => ⟨fun h => (silent i h).elim,fun h => (empty i h).elim⟩⟩⟩
  refine .inr ⟨⟨s,(xy s).mpr ys⟩,?_,?_⟩
  · intro a xa
    have ya := (xy a).mp xa
    obtain ⟨b,yb,ab⟩ := branch_second w ee ya
    obtain ⟨z,az,yz⟩ := branch_second w ee (w.1 _ _ ya)
    exact ⟨⟨b,(xy b).mpr yb,ab⟩,z,w.1 _ _ az,fun h => yz ((only z).mp h)⟩
  intro a b xa xb apart
  have ay := w.1 _ _ ((xy a).mp xa)
  have by' := w.1 _ _ ((xy b).mp xb)
  have test (z : X) : (∀ i, R x i ↔ Q z i) ↔ Q a z ∧ Q b z :=
    ⟨fun h => ⟨w.1 _ _ ((h a).mp xa),w.1 _ _ ((h b).mp xb)⟩,
      fun h => (only z).mpr (branch_unique w ee apart ay by' h.1 h.2)⟩
  refine ⟨test,?_,?_⟩
  · intro S views i
    constructor
    · exact fun h => ⟨y,ay,by',(use y xy S views i).mp h⟩
    rintro ⟨z,az,bz,zi⟩
    exact (use z ((test z).mpr ⟨az,bz⟩) S views i).mpr zi
  obtain ⟨p,atP,pin⟩ := branch_pin w a b
  obtain ⟨c,pp,answer⟩ := branch_normal w ee atP pin
  obtain ⟨live,v,cv,av,bv,_⟩ := answer.resolve_left (fun h => h.2 ⟨y,ay,by'⟩)
  have matchV := (test v).mpr ⟨av,bv⟩
  exact ⟨p,c,v,atP,pin,pp,live,cv,matchV,use v matchV⟩

#print axioms branch_second
#print axioms branch_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
