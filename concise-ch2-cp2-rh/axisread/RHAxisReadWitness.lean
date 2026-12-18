import RHAxisReadPoint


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

/-- A path rooted at c extends to a paired change. Its partner at
    z contacts c. Any other aligned b contacting c has that same
    row, so even the name b can be realized. -/
theorem axisread_partner (w : rw_marked Q z o f M D P)
    (zz : Q z z) (bc : Q b c) (zb : Contact.A Q z b)
    (cc : ContactPath Q z c z c) :
    ∃ H, Contact.Paired Q H (ContactPath Q z c) ∧ H z b := by
  obtain ⟨_,ret⟩ := incidence_image w cc
  have p := repeat_paired.mpr (sc_swap w.1 (repeat_paired.mp (incidence_return.mp ret)))
  obtain ⟨a,za⟩ := p.1.1 z
  have ba := (p.1.2.2 za b).mp (local_incidence zb)
  have row := ge_touch (frame_direction.mp ba) bc ((p.2.2 za cc).mp zz)
  exact ⟨_,reread_names p,a,za,am_rev row⟩

/-- A detected contact on the changing row gives a path based at
    this very row. No separate reference is chosen. -/
theorem axisread_witness (w : rw_marked Q z o f M D P)
    (h : (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) (zz : Q z z) :
    (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u := by
  obtain ⟨det,u,v,zu,uv,all⟩ := h
  have cover := incidence_identity w
  have extend := fun a => incidence_image (a:=a) w
  refine ⟨?_,u,v,zu,(incidence_compare cover extend).mp uv,?_⟩
  · intro zx
    rcases det zx with zero|⟨_,_,i,p,zi,ix⟩
    · exact .inl zero
    obtain ⟨j,zj⟩ := p.2.1.1 z
    exact .inr ⟨i,j,incidence_return.mpr (incidence_pair w.1 cover p zi zj),
      incidence_lift p zi zi (cover z),ix⟩
  intro b c j bc zb cc xj
  obtain ⟨_,p,hit⟩ := axisread_partner w zz bc zb cc
  exact (incidence_compare cover extend).mp (all _ _ p b j hit xj)

theorem axisread_finite (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u) := by
  have res := axisread_extract h
  obtain ⟨own,cyc⟩ := axisread_necessary res
  obtain ⟨sym,ret⟩ := unitrow_reverse_iff.mp res.2
  intro x k t
  constructor
  · intro kt
    obtain ⟨e,ee⟩ := recenter_mark ret kt
    obtain ⟨_,_,_,s⟩ := unitrow_criterion.mpr ⟨ee,res⟩
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp ret).1 x k t kt
    have short := (pointlaw_bounded s ee zero).mpr (recenter_rev l)
    refine ⟨o,d,k,zero,fun _ _ _ _ => pointlaw_invariant s ee zero,short,short,sym _ _ kt,?_⟩
    intro kk
    obtain ⟨_,_,_,p⟩ := unitrow_criterion.mpr ⟨kk,res⟩
    obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp p)
    exact axisread_witness w ⟨fun kx => (own k x kk kx).2.2,cyc k x kk⟩ kk
  rintro ⟨o,d,z,zero,_,l,r,tz,_⟩
  exact (ret x k t).mpr ⟨o,d,z,zero,recenter_rev (pointlaw_link l),pointlaw_link r,sym _ _ tz⟩

theorem axisread_finite_iff :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨
        ∃ p q, PathReturn Q z p q ∧ ContactPath Q z p z p ∧ Q p x) ∧
      ∃ u v, Contact.A Q z u ∧ PathMatch Q z u z z v ∧
        ∀ b c j, Q b c → Contact.A Q z b → ContactPath Q z c z c →
          ContactPath Q z c x j → PathMatch Q z b j v u)) ↔
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) :=
  ⟨axisread_points,axisread_finite⟩

#print axioms axisread_partner
#print axioms axisread_witness
#print axioms axisread_finite
#print axioms axisread_finite_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
