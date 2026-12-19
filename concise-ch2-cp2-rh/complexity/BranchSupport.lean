import BranchReflection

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

/-- A local square equation can be read on the unit row and conversely
    that row determines the entire product. -/
theorem branch_root_scale (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (ex : ∀ i, R e i ↔ Q x i)
    (s : SameViews Q T) (ea : ∀ i, T e i ↔ Q a i) :
    (∀ i j, ReadThrough Q T T i j ↔ R i j) ↔ am_mul Q e o a a x := by
  constructor
  · intro root
    exact ((branch_action w ee s ea).2.2 a x).mp
      (fun i => (views_through s ea).symm.trans ((root e i).trans (ex i)))
  exact fun aa => (branch_same_scale w (views_product w.1 s s) r
    (branch_product w s ea ea aa) ex).mpr am_refl

/-- The next symmetry test is exactly the current contact test. -/
theorem branch_next_symmetry (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (s : SameViews Q T)
    (root : ∀ i j, ReadThrough Q T T i j ↔ R i j) :
    (∀ i j, T i j ↔ T j i) ↔ ∃ z, R z z := by
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨a,ea,_⟩ := branch_scale w s
  have aa := (branch_root_scale w ee r ex s ea).mp root
  exact (branch_symmetric w ee s ea).trans
    ((branch_real_square w aa).trans (branch_hit w ee r ex).symm)

/-- Construct the unique witness with a diagonal contact. This does
    not require selecting from an enumeration of terminal tables. -/
theorem branch_continue (w : rw_marked Q e o f M D P) (ee : Q e e)
    (r : SameViews Q R) (h : ∃ z, R z z) :
    (∀ i j, R i j ↔ R j i) ∧
    ∃ T, SameViews Q T ∧ (∃ z, T z z) ∧ (∀ i j, ReadThrough Q T T i j ↔ R i j) ∧
      ∀ S, SameViews Q S → (∀ i j, ReadThrough Q S S i j ↔ R i j) →
        ((∃ z, S z z) ↔ ∀ i j, T i j ↔ S i j) := by
  obtain ⟨x,ex,_⟩ := branch_scale w r
  have live := (branch_action w ee r ex).2.1
  have hx := (branch_hit w ee r ex).mp h
  obtain ⟨a,ha,aa⟩ := branch_real_root w hx
  have nz : ¬ SameRow Q a o := fun z => live ((am_zero w aa).mpr (.inl z))
  obtain ⟨H,J,pair,unit⟩ := (ra_axis w (ad_axis w aa)).resolve_left nz
  obtain ⟨T,s,map,_⟩ := views_table w.1 (repeat_paired.mpr pair)
  have ea := map e a unit
  have hit := (branch_hit w ee s ea).mpr ha
  refine ⟨(branch_symmetric w ee r ex).mpr (ro_self w hx),T,s,hit,
    (branch_root_scale w ee r ex s ea).mpr aa,?_⟩
  intro S t root
  obtain ⟨b,eb,_⟩ := branch_scale w t
  have bb := (branch_root_scale w ee r ex t eb).mp root
  constructor
  · intro hb
    rcases rr_square_split w aa bb with eq|neg
    · exact (branch_same_scale w s t ea eb).mpr eq
    exact (nz (ro_proper w ha ((branch_hit w ee t eb).mp hb) neg).1).elim
  intro eq
  obtain ⟨z,hz⟩ := hit
  exact ⟨z,(eq z z).mp hz⟩

/-- Compare every family which stays symmetric and can continue at
    each of its tables. The largest such family has a direct entry test.
    Membership in any of them forces exactly the same next choice. -/
theorem branch_support (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let closed := fun C : (X → X → Prop) → Prop =>
      ∀ R, C R → SameViews Q R ∧ fixed R ∧ ∃ T, C T ∧ root R T
    let Dg := fun R => SameViews Q R ∧ hit R
    Dg Q ∧ closed Dg ∧
    (∀ R, Dg R ↔ ∃ C, closed C ∧ C R) ∧
    (∀ R, SameViews Q R → ∀ T, root R T → (fixed T ↔ hit R)) ∧
    ∀ R, Dg R → ∃ T, Dg T ∧ root R T ∧
      (∀ U, root R U → (hit U ↔ ∀ i j, T i j ↔ U i j)) ∧
      ∀ C, closed C → C R → ∃ U, C U ∧ root R U ∧ ∀ i j, T i j ↔ U i j := by
  intro root fixed hit closed Dg
  have maximal (C : (X → X → Prop) → Prop) (cl : closed C) (R : X → X → Prop)
      (h : C R) : Dg R := by
    obtain ⟨r,_,T,ct,s,eq⟩ := cl _ h
    exact ⟨r,(branch_next_symmetry w ee r s eq).mp (cl T ct).2.1⟩
  have self : closed Dg := by
    rintro R ⟨r,h⟩
    obtain ⟨sym,T,s,yes,eq,_⟩ := branch_continue w ee r h
    exact ⟨r,sym,T,⟨s,yes⟩,s,eq⟩
  refine ⟨⟨views_self Q,e,ee⟩,self,?_,fun _ r _ t => branch_next_symmetry w ee r t.1 t.2,?_⟩
  · intro R
    refine ⟨fun h => ⟨Dg,self,h⟩,?_⟩
    rintro ⟨C,cl,h⟩
    exact maximal C cl R h
  rintro R ⟨r,h⟩
  obtain ⟨_,T,s,yes,eq,only⟩ := branch_continue w ee r h
  refine ⟨T,⟨s,yes⟩,⟨s,eq⟩,fun _ u => only _ u.1 u.2,?_⟩
  intro C cl cr
  obtain ⟨U,cu,u⟩ := (cl R cr).2.2
  exact ⟨U,cu,u,(only U u.1 u.2).mp (maximal C cl U cu).2⟩

#print axioms branch_root_scale
#print axioms branch_next_symmetry
#print axioms branch_continue
#print axioms branch_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
