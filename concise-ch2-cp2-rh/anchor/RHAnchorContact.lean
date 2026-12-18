import RHAnchorTurn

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

/-- Apply the contact tests to the partner itself. No new occurrence
    of a prescribed motion, a supplied reproduction law or a unit-column
    hypothesis is needed. The canonical turn compares with the original
    motion on exactly the same two marks. -/
theorem anchor_contact (s : rax_solution Q e K L) :
    let T := Links L
    Contact.Reproduce T e ∧
    rax_solution T e (RecoverFirst L) L ∧
    (∃ b, Origin T b) ∧
    (∃ r i, Origin T r ∧ ∀ t, L r t i ∧ L t r i) ∧
    (∀ i, hs_unit L i → ¬ L e e i) ∧
    (∀ x i, ConstantRow L x i → Origin T x) ∧
    (∀ x, ∃ a, Aligned T e a ∧ Same T e x a) ∧
    (∀ x y, (T x y ∨ ¬ T x y) ∧ (T x y ↔ ∃ z, L x y z ∧ L e e z)) ∧
    ∃ f R, hs_perp_motion T R ∧ R f e ∧ hs_perp_motion T (TurnAt T f e) ∧
      TurnAt T f e f e ∧
      ∀ x u v, R x u → TurnAt T f e x v → Contact.Row T u v := by
  intro T
  obtain ⟨fixed,single,col,unit,loop,run,R,_,f,_,tr,fe,ej,jj,quiet,both,place⟩ := contact_tests s
  have off : ¬ ∀ y, Contact.A T e y := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp contact_sym loop off run tr ej jj quiet
  have again := contact_output fixed single unit loop rot fe run both col place
  have blank := contact_blank fixed single rot loop
  have ff := (rot.1.edge fe fe).mpr loop
  have silent : sx_quiet T f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (contact_sym _ _ et)
  obtain ⟨canon,across,_,_,_,_,_,_⟩ := anchor_turn again loop ff silent
  have test := contact_directions again loop
  obtain ⟨o,_,_,_,_,w,_,l⟩ := au_criterion.mp (rax_solution_iff.mp again)
  have whole := raw_complete test
  have move := (shear_rank contact_sym loop whole rot fe (shear_comparison w loop rot fe)).2
  have eq := lift_from_motion contact_sym loop whole rot fe (self_witness w).1 both move
  refine ⟨run,again,blank,?_,fun _ => contact_forbid fixed single unit loop rot,
    fun _ _ => contact_constant fixed single unit loop rot fe run both,?_,?_,
    f,R,rot,fe,canon,across,fun _ _ _ => spin_only contact_sym loop run rot fe eq canon across⟩
  · obtain ⟨z,_,cell,_⟩ := loop.elim id id
    obtain ⟨i,ui,r,full,_,_,_,_,⟨B,probe,_⟩,_⟩ := (fixed _ _ _).mpr cell
    have neutral (t : X) : L r t i ∧ L t r i := by
      obtain ⟨left,right⟩ := contact_neutral full probe i t
      exact ⟨(fixed _ _ _).mp ⟨i,ui,r,full,left⟩,(fixed _ _ _).mp ⟨i,ui,r,full,right⟩⟩
    exact ⟨r,i,contact_clear fixed single rot neutral,neutral⟩
  · intro x
    obtain ⟨z,entry⟩ := col x
    exact contact_project fixed single unit loop rot fe run both entry
  intro x y
  obtain ⟨z,value,_⟩ := (ac_total w x y).2
  have entry := (l _ _ _).mpr value
  refine ⟨contact_decide fixed single unit loop rot fe run both entry,
    fun h => ⟨z,entry,contact_pole fixed single unit loop rot fe run both h entry⟩,?_⟩
  rintro ⟨b,xy,ee⟩
  have zero := ((act_links again e e).2.mp loop e b).mp ((act_read again e e b).2.mpr ee)
  exact ((ac_partner_zero w ((l _ _ _).mp xy)).1 loop).mp ((am_is_zero w).mp zero)

#print axioms anchor_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
