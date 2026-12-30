import RHAxisReadRoute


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

/-- Only the forward use of the path comparison is needed.
    Every paired change provides each of the paths tested. -/
theorem axisread_match (cover : ∀ x, ContactPath Q z z x x)
    (m : PathMatch Q z x y u v) : Contact.Match Q x y u v := by
  intro H G p i j xi uj
  obtain ⟨a,za⟩ := p.1.1 z
  exact m a i j (incidence_lift p za za (cover z))
    (incidence_lift p za xi (cover x)) (incidence_lift p za uj (cover u))

/-- The point test uses only one ordinary contact and paths from
    the returning point. It need not first certify that both paths
    form a pair returning the table. -/
theorem axisread_local (sym : ∀ x y, Q x y → Q y x) (zz : Q z z)
    (cover : ∀ x, ContactPath Q z z x x)
    (test : (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u) :
    (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u := by
  obtain ⟨det,u,v,zu,uv,all⟩ := test
  refine ⟨?_,u,v,zu,axisread_match cover uv,?_⟩
  · intro zx
    rcases det zx with zero|⟨p,q,ret,zp,px⟩
    · exact .inl zero
    exact .inr ⟨_,_,p,incidence_return.mp ret,zp,px⟩
  intro H G p i j zi xj
  obtain ⟨c,zc⟩ := p.2.1.1 z
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  exact axisread_match cover (all i c j ((p.2.2 zi zc).mp zz)
    ((p.1.2.2 zi z).mp (.inl am_refl)) (incidence_lift swap zc zc (cover z))
    (incidence_lift swap zc xj (cover x)))

theorem axisread_points (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) := by
  have full := axisread_unbound (R:=fun z x => Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u) h
  have sym := unitrow_reverse (axisread_reverse (R:=fun z x => Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u) full)
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,z,zero,l,r,tz,test⟩ := (full x k t).mp kt
    exact ⟨o,d,z,zero,l,r,tz,fun zz => axisread_local sym zz (axisread_cover h zz) (test zz)⟩
  rintro ⟨_,_,_,_,l,r,tz,_⟩
  exact (axisread_common (R:=fun z x => Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u) h (recenter_join l r) t).mpr (sym _ _ tz)

#print axioms axisread_match
#print axioms axisread_local
#print axioms axisread_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
