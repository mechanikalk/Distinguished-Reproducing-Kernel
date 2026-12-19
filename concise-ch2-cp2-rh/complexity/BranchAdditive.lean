import BranchWeights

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

variable {A B U V W : X → X → Prop} {i j k m : X}

/-- If two readings exclude each other, the recovered addition gives
    the value of their union on every representative of the rows. -/
theorem branch_exclusive_sum (w : rw_marked Q e o f M D P) {F G H : Prop}
    (split : H ↔ F ∨ G) (apart : ¬ (F ∧ G))
    (wa : (F ∧ SameRow Q a e) ∨ (¬ F ∧ SameRow Q a o))
    (wb : (G ∧ SameRow Q b e) ∨ (¬ G ∧ SameRow Q b o)) (c : X) :
    ((H ∧ SameRow Q c e) ∨ (¬ H ∧ SameRow Q c o)) ↔ IntrinsicSum Q a b c := by
  rcases wa with ⟨yes,ae⟩|⟨no,ao⟩
  · obtain ⟨_,bo⟩ := wb.resolve_left (fun p => apart ⟨yes,p.1⟩)
    have hit := split.mpr (.inl yes)
    exact ⟨fun p => (rc_add_zero w bo).mpr
        (am_trans ae (am_rev (p.resolve_right (fun q => q.1 hit)).2)),
      fun add => .inl ⟨hit,am_trans (am_rev ((rc_add_zero w bo).mp add)) ae⟩⟩
  rcases wb with ⟨yes,be⟩|⟨none,bo⟩
  · have hit := split.mpr (.inr yes)
    exact ⟨fun p => an_swap w ((rc_add_zero w ao).mpr
        (am_trans be (am_rev (p.resolve_right (fun q => q.1 hit)).2))),
      fun add => .inl ⟨hit,am_trans (am_rev ((rc_add_zero w ao).mp (an_swap w add))) be⟩⟩
  have miss : ¬ H := fun h => none ((split.mp h).resolve_left no)
  exact ⟨fun p => (rc_add_zero w bo).mpr
      (am_trans ao (am_rev (p.resolve_left (fun q => miss q.1)).2)),
    fun add => .inr ⟨miss,am_trans (am_rev ((rc_add_zero w bo).mp add)) ao⟩⟩

/-- Every two distinct roots exhaust the possibilities, regardless of
    the order or the representatives in which they are presented. -/
theorem branch_cover (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    ∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
      ∀ A, root R A → equal S A ∨ equal T A := by
  intro equal root R S T r s h diff A u
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨a,ea,_⟩ := branch_scale w s.1
  obtain ⟨b,eb,_⟩ := branch_scale w h.1
  obtain ⟨c,ec,_⟩ := branch_scale w u.1
  have aa := (branch_root_scale w ee r ex s.1 ea).mp s.2
  have bb := (branch_root_scale w ee r ex h.1 eb).mp h.2
  have cc := (branch_root_scale w ee r ex u.1 ec).mp u.2
  have ab := (rr_square_split w aa bb).resolve_left
    (fun eq => diff ((branch_same_scale w s.1 h.1 ea eb).mpr eq))
  rcases rr_square_split w aa cc with same|ac
  · exact .inl ((branch_same_scale w s.1 u.1 ea ec).mpr same)
  exact .inr ((branch_same_scale w h.1 u.1 eb ec).mpr ((an_group w).cancel ab ac am_refl))

/-- A shared hit would identify terminals from disjoint subtrees.
    Thus the parent reading is exactly the sum on the two children. -/
theorem branch_additive (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let occurs := fun d R i j => ∃ U, level d R U ∧ U i j
    let weight := fun d R i j b =>
      (occurs d R i j ∧ SameRow Q b e) ∨ (¬ occurs d R i j ∧ SameRow Q b o)
    ∀ R S T, SameViews Q R → root R S → root R T → ¬ equal S T →
      ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
        ∀ i j, (occurs m R i j ↔ occurs d S i j ∨ occurs d T i j) ∧
          ¬ (occurs d S i j ∧ occurs d T i j) ∧
          ∀ a b, weight d S i j a → weight d T i j b →
            ∀ c, weight m R i j c ↔ IntrinsicSum Q a b c := by
  intro equal move stage level root occurs weight R S T r s h diff d m hd dd i j
  have first := branch_front w ee hd dd R r
  have split : occurs m R i j ↔ occurs d S i j ∨ occurs d T i j := by
    constructor
    · rintro ⟨U,term,hit⟩
      obtain ⟨A,rt,_,y,ey,out⟩ := (first U).mp term
      rcases branch_cover w ee R S T r s h diff A rt with sa|ta
      · exact .inl ⟨U,⟨s.1,y,fun k => (sa e k).trans (ey k),out⟩,hit⟩
      exact .inr ⟨U,⟨h.1,y,fun k => (ta e k).trans (ey k),out⟩,hit⟩
    rintro (⟨U,u,p⟩|⟨U,u,p⟩)
    · exact ⟨U,(first U).mpr ⟨S,s,u⟩,p⟩
    exact ⟨U,(first U).mpr ⟨T,h,u⟩,p⟩
  have one : ¬ (occurs d S i j ∧ occurs d T i j) := by
    rintro ⟨⟨U,u,p⟩,⟨V,v,q⟩⟩
    have distinct := (branch_leaf w ee).2 d S T U V u v
    obtain ⟨_,_,_,l,_⟩ := u
    obtain ⟨_,_,_,z,_⟩ := v
    exact diff (distinct (((branch_identify w ee l).2 i j p V z).mp q))
  exact ⟨split,one,fun _ _ a b => branch_exclusive_sum w split one a b⟩

#print axioms branch_exclusive_sum
#print axioms branch_cover
#print axioms branch_additive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
