import BranchJoinedRead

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
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Build a relation at a requested cell using only its target and a
    reference table. It is the least relation containing the reference
    and every passing terminal. -/
theorem branch_overlay_cells (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let fits := fun F : (X → X → Prop) → Prop => ∀ U, F U → SameViews Q U
    let joined := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let family := fun m R B T U => equal T U ∨ level m R U ∧ avoids B U
    let overlay := fun m R B (T : X → X → Prop) i j =>
      T i j ∨ level m R (target Q i j) ∧ avoids B (target Q i j)
    ∀ m R B T, SameViews Q T →
      fits (family m R B T) ∧ equal (overlay m R B T) (joined (family m R B T)) := by
  intro equal move stage level fits joined query target avoids family overlay m R B T t
  have stable (U V : X → X → Prop) (uv : equal U V) : avoids B U ↔ avoids B V := by
    have step := branch_product_congr (Q:=Q) uv
      (branch_product_congr (Q:=Q) (show equal Q Q from fun _ _ => Iff.rfl) uv)
    exact ⟨fun h j b p => h j b ((step e j).mpr p),fun h j b p => h j b ((step e j).mp p)⟩
  constructor
  · intro U p
    rcases p with eq|h
    · exact views_congr t eq
    exact branch_last Q e o m R U h.1
  intro i j
  obtain ⟨hit,pin⟩ := (branch_query w ee back face sq miss Q (views_self Q) i j).2.1
    i (fun _ => Iff.rfl)
  constructor
  · intro h
    rcases h with p|p
    · exact ⟨T,.inl (fun _ _ => Iff.rfl),p⟩
    exact ⟨_,.inr p,hit⟩
  rintro ⟨U,h,p⟩
  rcases h with eq|⟨u,k⟩
  · exact .inl ((eq i j).mpr p)
  have eq := (pin U (branch_last Q e o m R U u)).mp p
  exact .inr ⟨branch_change Q e o m R _ _ u (fun x y => (eq x y).symm),(stable _ _ eq).mpr k⟩

/-- A passing terminal supplies its distinct companion. Both have
    the same parent, so both avoid every forbidden contact. -/
theorem branch_overlay_agreement (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let agree := fun F : (X → X → Prop) → Prop => ∀ U V, F U → F V → equal U V
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let family := fun m R B T U => equal T U ∨ level m R U ∧ avoids B U
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R B T,
        (agree (family m R B T) ↔ ¬ finds m R (avoids B)) := by
  intro equal move stage level finds agree query avoids family d m hd dd R B T
  constructor
  · rintro a ⟨U,u,p⟩
    obtain ⟨v,z⟩ := (branch_project w d m hd dd R U).mp u
    obtain ⟨rt,apart⟩ := branch_exchange w ee face sq miss U v
    have other := (branch_root_level w d m hd dd R _ _ rt).mpr z
    obtain ⟨stable,_,test⟩ := (branch_earlier_answers w ee back face sq miss turn).1 B
    have alt := (test _ rt.1).mpr ((stable _ _ rt.2).mpr ((test U v).mp p))
    exact apart (a U _ (.inr ⟨u,p⟩) (.inr ⟨other,alt⟩))
  intro no U V h k i j
  have left := h.resolve_right (fun p => no ⟨U,p⟩)
  have right := k.resolve_right (fun p => no ⟨V,p⟩)
  exact (left i j).symm.trans (right i j)

#print axioms branch_overlay_cells
#print axioms branch_overlay_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
