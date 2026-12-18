import RHRegisterContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- Every self-contacting perpendicular mark admits a motion.
    Begin with the available motion and correct its image on the
    unit direction by a contact-preserving change of scale. -/
theorem anchor_marks (s : rax_solution Q e K L) (loop : Q e e) :
    (∃ R, hs_perp_motion Q R ∧ R f e) ↔ Q f f ∧ sx_quiet Q f e := by
  have test := contact_directions s loop
  have sym := test.1
  constructor
  · rintro ⟨R,rot,fe⟩
    exact ⟨(rot.1.edge fe fe).mpr loop,fun t ft et =>
      rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)⟩
  rintro ⟨ff,quiet⟩
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart test
  obtain ⟨J,rot,_⟩ := hs_perp_exists w
  obtain ⟨g,fg⟩ := rot.1.left f
  have gg := (rot.1.edge fg fg).mp ff
  obtain ⟨_,_,atG⟩ := (act_loop s loop).mpr gg
  have read := contact_directions atG gg
  obtain ⟨_,_,_,_,_,wg⟩ := contact_chart read
  have same : Same Q f e g := fun t ft =>
    ⟨fun et => (quiet t ft et).elim,fun gt =>
      (rot.2 f g fg t (total_aligned_flip (rw_align ft)) (sym _ _ gt)).elim⟩
  have ge := (local_polar sym gg (raw_complete read) rot fg (contact_joint wg gg rot fg) e).mp
    ((frame_directional sym).mpr same)
  obtain ⟨H,G,p,eg⟩ := (contact_reach sym loop test.2.2.1
    (total_aligned_flip (frame_direction.mp ge))).resolve_left (fun z => z g gg)
  have pair := repeat_paired.mpr p
  have tr : ContactTransport Q H G :=
    ⟨pair.1.1,pair.1.2.1,pair.2.1.1,pair.2.1.2.1,pair.2.2,
      fun {_ _ _} xu yu k => (pair.1.2.2 xu k).trans (pair.2.1.2.2 yu k).symm⟩
  have bridge := contact_bridge sym loop (repeat_outside w loop) test.2.2.1 tr loop eg eg gg
  refine ⟨fun x u => ∃ t, J x t ∧ H u t,⟨⟨?_,?_,?_⟩,?_⟩,g,fg,eg⟩
  · intro x
    obtain ⟨t,xt⟩ := rot.1.left x
    obtain ⟨u,ut⟩ := bridge.right t
    exact ⟨u,t,xt,ut⟩
  · intro u
    obtain ⟨t,ut⟩ := bridge.left u
    obtain ⟨x,xt⟩ := rot.1.right t
    exact ⟨x,t,xt,ut⟩
  · rintro x y u v ⟨a,xa,ua⟩ ⟨b,yb,vb⟩
    exact (rot.1.edge xa yb).trans (bridge.edge ua vb).symm
  rintro x u ⟨t,xt,ut⟩ y yx yu
  obtain ⟨v,yv⟩ := p.2.1.1 y
  have vx := total_aligned_flip ((p.2.1.2.2 yv x).mp (total_aligned_flip yx))
  exact rot.2 x t xt v vx (sym _ _ ((p.2.2 ut yv).mp (sym _ _ yu)))

/-- The two marks fix the whole motion up to row names. The
    canonical relation realizes every representative, so its square,
    inverse and fourth iterate can be tested on the given names. -/
theorem anchor_turn (s : rax_solution Q e K L) (loop : Q e e)
    (ff : Q f f) (quiet : sx_quiet Q f e) :
    let J := TurnAt Q f e
    hs_perp_motion Q J ∧ J f e ∧
    (∀ R, hs_perp_motion Q R → R f e →
      (∀ x u, J x u ↔ ∃ v, R x v ∧ Contact.Row Q v u) ∧
      (∀ x u v, R x u → J x v → Contact.Row Q u v)) ∧
    (∃ o, Origin Q o ∧ ∀ x z, (∃ y, J x y ∧ J y z) ↔ IntrinsicSum Q x z o) ∧
    (∀ x y, J x y ↔ ∃ z u, J y z ∧ J z u ∧ J u x) ∧
    (∀ x, ∃ y z u, J x y ∧ J y z ∧ J z u ∧ J u x) ∧
    (∀ x y z u v, J x y → J y z → J z u → J u v → Contact.Row Q x v) ∧
    (∀ x y u v, J x u → J y v → Contact.Match Q u v y x) := by
  intro J
  obtain ⟨R,rot,fe⟩ := (anchor_marks s loop).mpr ⟨ff,quiet⟩
  have test := contact_directions s loop
  have sym := test.1
  have run := test.2.2.1
  have whole := raw_complete test
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart test
  obtain ⟨both,move⟩ := shear_rank sym loop whole rot fe (shear_comparison w loop rot fe)
  have eq := lift_from_motion sym loop whole rot fe (self_witness w).1 both move
  have one := spin_trials sym loop run rot fe eq
  obtain ⟨canon,across⟩ := spin_canonical sym loop run ff quiet eq one
  refine ⟨canon,across,?_,⟨o,ra_origin w,?_⟩,
    fun _ _ => spin_inverse sym loop run ff quiet eq one,
    spin_every sym loop run ff quiet eq one,
    fun _ _ _ _ _ => spin_period sym loop run ff quiet eq one,
    spin_law sym loop run ff quiet eq one⟩
  · intro S other mark
    exact ⟨spin_graph sym loop run other mark eq,
      fun _ _ _ => spin_only sym loop run other mark eq canon across⟩
  intro x z
  constructor
  · rintro ⟨y,xy,yz⟩
    exact hs_motion_twice w canon xy yz
  intro xz
  obtain ⟨y,xy⟩ := one x
  obtain ⟨u,yu⟩ := one y
  exact ⟨y,xy,spin_rename yu (an_unique w (hs_motion_twice w canon xy yu) xz)⟩

#print axioms anchor_marks
#print axioms anchor_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
