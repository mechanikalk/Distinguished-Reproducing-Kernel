import RHPointLawBound


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}
/-- Use the projection and the internal contact to find a path
    that detects the original x. Blanks need only the identity. -/
theorem pointlaw_witness (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (cover : ∀ x, ContactPath Q e e x x) (kt : Q k t)
    (hit : Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H k a)
    (same : Contact.Agree Q k x a) :
    (∀ i, Contact.A Q i k → Contact.A Q i a) ∧
    ∃ p q, PathReturn Q e p q ∧ (Origin Q a ∨ ∃ i, ContactPath Q e p k i ∧ Q i x) := by
  have sym := contactlaw_symmetry h
  rcases hit with blank|⟨_,_,pair,ka⟩
  · obtain ⟨p,q,ret,_⟩ := pointlaw_paths sym cover (repeat_paired.mpr (sc_refl Q))
    exact ⟨fun _ _ => .inr (fun ⟨t,_,at'⟩ => blank t at'),p,q,ret,.inl blank⟩
  have along (i : X) := (pair.1.2.2 ka i).mp
  obtain ⟨j,tj⟩ := pair.2.1.1 t
  obtain ⟨i,ki,ai⟩ := contactlaw_internal h ((pair.2.2 ka tj).mp kt) (along k (.inl am_refl))
  have ix := sym _ _ ((same i ki).mpr ai)
  obtain ⟨_,_,move,hi⟩ := (contactlaw_fixed h kt ki).resolve_left (fun zero => zero x ix)
  obtain ⟨p,q,ret,f,_⟩ := pointlaw_paths sym cover move
  exact ⟨along,p,q,ret,.inr ⟨i,f k i hi,ix⟩⟩

theorem pointlaw_recover (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a := by
  obtain ⟨e,K,L,ee,s⟩ := contactlaw_criterion.mpr h
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have sym := contactlaw_symmetry h.2
  have cover := incidence_identity w
  have reverse := contactlaw_reverse h.2
  intro r k t x
  constructor
  · intro kt
    obtain ⟨o,d,blank,left⟩ := (recenter_split.mp (unitrow_reverse_iff.mp reverse).2).1 r k t kt
    have short := (pointlaw_bounded s ee blank).mpr (recenter_rev left)
    obtain ⟨a,u,hit,all,back⟩ := contactlaw_project h.2 kt x
    obtain ⟨along,p,q,ret,obs⟩ := pointlaw_witness h.2 cover kt hit (contactlaw_agree sym all)
    refine ⟨o,d,k,a,u,blank,fun _ _ _ _ => pointlaw_invariant s ee blank,
      short,short,sym _ _ kt,along,e,p,q,ret,obs,?_,?_⟩
    · intro b c test y i j ky yi xj
      exact (pointlaw_match sym cover).mpr (all _ _ (incidence_return.mp test) y i j ky yi xj)
    exact fun v m => (pointlaw_match sym cover).mpr (back v ((pointlaw_match sym cover).mp m))
  rintro ⟨o,d,z,_,_,blank,_,left,right,tz,_⟩
  exact sym _ _ ((reverse r k t).mpr ⟨o,d,z,blank,recenter_rev (pointlaw_link left),
    pointlaw_link right,sym _ _ tz⟩)

#print axioms pointlaw_witness
#print axioms pointlaw_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
