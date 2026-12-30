import RHAxisReadBack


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

/-- The bounded predicate may be transported along any link.
    No properties of the far-end test are required. -/
theorem axisread_common (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      R z x) (link : PairLink Q x k x y) :
    Contact.Row Q k y := by
  have go {a b t : X} (l : PairLink Q x a x b) (at' : Q a t) : Q b t := by
    obtain ⟨o,d,z,zero,stable,left,rest⟩ := (h x a t).mp at'
    exact (h x b t).mpr ⟨o,d,z,zero,stable,(pointlaw_stable l stable).mp left,rest⟩
  exact fun _ => ⟨go link,go (recenter_rev link)⟩

theorem axisread_unbound (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      R z x) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x := by
  have sym (k t : X) (kt : Q k t) : Q t k := by
    obtain ⟨_,_,z,_,_,l,r,tz,_⟩ := (h k k t).mp kt
    have kz := axisread_common h (recenter_join (recenter_rev (pointlaw_link l)) (pointlaw_link r))
    obtain ⟨o,d,b,zero,stable,left,right,zb,rest⟩ := (h t t z).mp tz
    exact (h t t k).mpr ⟨o,d,b,zero,stable,left,right,(kz b).mpr zb,rest⟩
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,z,zero,_,l,r,rest⟩ := (h x k t).mp kt
    exact ⟨o,d,z,zero,recenter_rev (pointlaw_link l),pointlaw_link r,rest⟩
  rintro ⟨_,_,_,_,l,r,tz,_⟩
  exact (axisread_common h (recenter_join l r) t).mpr (sym _ _ tz)

/-- A change of reference to the same row only changes the first
    two contacts in the identity path. -/
theorem axisread_rename (kz : Contact.Row Q k z)
    (cover : ∀ x, ContactPath Q k k x x) (x : X) :
    ContactPath Q z z x x := by
  obtain ⟨dirs,zero|⟨a,b,⟨ab,t,s,kt,at',ts,ks,bs⟩,rest⟩⟩ := cover x
  · exact ⟨dirs,.inl zero⟩
  exact ⟨dirs,.inr ⟨a,b,⟨ab,t,s,(kz t).mp kt,at',ts,(kz s).mp ks,bs⟩,rest⟩⟩

/-- At a unit, use the unit itself as probe. Detection alone
    provides coverage for every other cell in the row. -/
theorem axisread_cover (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) (kk : Q k k) :
    ∀ x, ContactPath Q k k x x := by
  obtain ⟨z,kz,zz,test⟩ := axisread_probe (R:=fun z x => Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)
    (axisread_unbound (R:=fun z x => Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u) h) kk k
  obtain ⟨_,_,ret,_⟩ := ((test zz).1 (.inl kz)).resolve_left (fun zero => zero k kk)
  exact axisread_rename (am_rev kz) (pointlaw_cover ret)

#print axioms axisread_common
#print axioms axisread_unbound
#print axioms axisread_rename
#print axioms axisread_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
