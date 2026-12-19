import BranchInterval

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

variable {m : X}

/-- Join two disjoint collections of rows indexed by the same initial
    interval. The shift acts on the second collection only. Equality of
    recovered indices and equality of observed rows reflect each other. -/
theorem branch_join (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nz : ¬ SameRow Q d o) (dd : IntrinsicSum Q d d m)
    {A B C : X → Prop} (cover : ∀ x, C x ↔ A x ∨ B x)
    (apart : ∀ x y, A x → B y → ¬ SameRow Q x y) :
    let indexed := fun d (A : X → Prop) =>
      ∃ R : X → X → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ a, R i a) ∧
        (∀ a, A a ↔ ∃ i, R i a) ∧
        ∀ i a, R i a → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j b, R j b → (SameRow Q i j ↔ SameRow Q a b)
    indexed d A → indexed d B → indexed m C := by
  intro indexed
  rintro ⟨R,rt,ra,ri⟩ ⟨S,st,sb,si⟩
  let J := fun i a => R i a ∨ ∃ k, IntrinsicSum Q d k i ∧ S k a
  have first : ro_less Q e o d m :=
    (roc_gap w hd (branch_add w hd hd dd)).mpr ⟨d,hd,nz,dd⟩
  have mixed {i j k a b : X} (r : R i a) (dj : IntrinsicSum Q d k j) (s : S k b) :
      (¬ SameRow Q i j) ∧ ¬ SameRow Q a b :=
    ⟨fun h => branch_lower w hd (si _ _ s).1 dj
       (ro_lt_rows w (ri _ _ r).2.1 h am_refl),
     apart _ _ ((ra a).mpr ⟨i,r⟩) ((sb b).mpr ⟨k,s⟩)⟩
  refine ⟨J,?_,?_,?_⟩
  · intro i hi lt
    rcases branch_cut w hd dd hi lt with low|⟨j,hj,low,dj⟩
    · obtain ⟨a,h⟩ := rt i hi low
      exact ⟨a,.inl h⟩
    obtain ⟨a,h⟩ := st j hj low
    exact ⟨a,.inr ⟨j,dj,h⟩⟩
  · intro a
    refine (cover a).trans ⟨?_,?_⟩
    · rintro (h|h)
      · obtain ⟨i,r⟩ := (ra a).mp h
        exact ⟨i,.inl r⟩
      obtain ⟨j,s⟩ := (sb a).mp h
      obtain ⟨i,dj⟩ := (an_group w).reversible.toProbeSum.total d j
      exact ⟨i,.inr ⟨j,dj,s⟩⟩
    rintro ⟨i,r|⟨j,_,s⟩⟩
    · exact .inl ((ra a).mpr ⟨i,r⟩)
    exact .inr ((sb a).mpr ⟨j,s⟩)
  rintro i a (r|⟨k,dk,s⟩)
  · obtain ⟨hi,lt,eq⟩ := ri _ _ r
    refine ⟨hi,ro_trans w lt first,?_⟩
    rintro j b (r'|⟨l,dl,s'⟩)
    · exact eq j b r'
    have h := mixed r dl s'
    exact ⟨fun ij => (h.1 ij).elim,fun ab => (h.2 ab).elim⟩
  obtain ⟨hk,lt,eq⟩ := si _ _ s
  refine ⟨branch_add w hd hk dk,(branch_shift w hd dd hk dk).mp lt,?_⟩
  rintro j b (r'|⟨l,dl,s'⟩)
  · have h := mixed r' dk s
    exact ⟨fun ij => (h.1 (am_rev ij)).elim,fun ab => (h.2 (am_rev ab)).elim⟩
  exact ⟨fun ij => (eq _ _ s').mp ((an_group w).cancel dk dl ij),
    fun ab => (an_group w).single ((ag_rows w am_refl ((eq _ _ s').mpr ab) am_refl).mp dk) dl⟩

#print axioms branch_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
