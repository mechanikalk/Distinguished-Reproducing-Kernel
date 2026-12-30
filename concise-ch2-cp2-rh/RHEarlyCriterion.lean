import RHEarlyAdjoints
import RHReadingClosure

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- The tests other than placement are sufficient for the exact
    equivalences below. Each clause is about the same relation and mark. -/
theorem early_alternatives (common : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) :
    ((∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔ (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e)) ∧
    ((∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔ (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∀ k : Nat,
      (∀ x, UnitStage Q e k x → UnitStage Q e (Nat.succ k) x) ∧
      ∃ x, Aligned Q e x ∧ ¬ Origin Q x ∧ UnitStage Q e (Nat.succ k) x ∧
        ∀ y, UnitStage Q e k y → ¬ SameRow Q x y)) ∧
    ((∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔ ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) := by
  obtain ⟨sym,loop,whole,R,S,f,j,tr,fe,ej,jj,quiet,both,M,y,m,fy,ye⟩ := common
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym loop whole tr fe ej jj quiet both m fy ye
  exact ⟨early_balance sym loop zero rot fe whole cover both slide oe,
    early_growth_balance sym loop zero rot fe whole cover both slide oe,
    early_cycle sym loop zero rot fe whole cover both slide oe⟩

/-- Placement is discharged in the reconstruction direction. The
    converse reads the diagonal property from the recovered geometry. -/
theorem early_criterion :
    DirectionTests Q e ↔
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ∧
    (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) := by
  constructor
  · intro h
    obtain ⟨sym,loop,whole,R,S,f,j,tr,fe,ej,jj,quiet,both,forward,_⟩ := raw_criterion.mp h
    have common : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e :=
      ⟨sym,loop,whole,R,S,f,j,tr,fe,ej,jj,quiet,both,forward⟩
    exact ⟨common,(early_alternatives common).1.mp
      (fun _ _ xe r z => (raw_diagonal h r).mp z e xe)⟩
  rintro ⟨⟨sym,loop,whole,_,_,_,_,tr,fe,ej,jj,quiet,both,_,_,m,fy,ye⟩,sep,move⟩
  exact early_recover sym loop whole tr fe ej jj quiet both m fy ye sep move

/-- The four-cycle alone accounts for the two remaining distinctions
    once the common relational tests have been established. -/
theorem early_solution :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ WholeReading Q e ∧
    ∃ R S f j, ContactTransport Q R S ∧ R f e ∧ R e j ∧ Q j j ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
      ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) := by
  have eq := (contact_direction_iff (Q := Q) (e := e)).symm.trans early_criterion
  constructor
  · intro s
    obtain ⟨common,h⟩ := eq.mp s
    have alt := early_alternatives common
    exact ⟨common,alt.2.2.mp (alt.1.mpr h)⟩
  rintro ⟨common,cycle⟩
  have alt := early_alternatives common
  exact eq.mpr ⟨common,alt.1.mp (alt.2.2.mpr cycle)⟩

#print axioms early_alternatives
#print axioms early_criterion
#print axioms early_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
