import RHStepPoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-- Two leaves each touch just their own hub. The hubs touch one
    another and themselves. The leaves have disjoint rows, yet (4)
    and (5) identify them and the resulting relation is fixed. -/
theorem step_no_blank :
    ∃ (X : Type) (Q : X → X → Prop),
      (∀ x y, Q x y → Q y x) ∧ (∀ x, ∃ y, Q x y) ∧
      (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
      ∃ x k, PointReturn Q x k ∧ ¬ Contact.Row Q x k := by
  let X := Bool × Bool
  let Q (x y : X) := (x.1 = true ∧ y.1 = true) ∨
    ((x.1 = true ∨ y.1 = true) ∧ x.2 = y.2)
  let hub (x : X) : X := (true,x.2)
  have touch (x : X) : Q x (hub x) := .inr ⟨.inr rfl,rfl⟩
  have sym (x y : X) (q : Q x y) : Q y x := by
    rcases q with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨b,a⟩
    exact .inr ⟨a.elim Or.inr Or.inl,b.symm⟩
  have common {x k : X} (a : Contact.A Q k x) (h : x.1 = true) : Contact.Row Q x k :=
    a.elim (fun row => row) (fun no => (no ⟨hub k,touch k,.inl ⟨h,rfl⟩⟩).elim)
  have leaf {x k : X} (lx : ¬ x.1 = true) (lk : ¬ k.1 = true) : PointReturn Q x k := by
    have hit {u t : X} (l : ¬ u.1 = true) (q : Q u t) : t.1 = true :=
      q.elim (fun h => h.2) (fun h => h.1.resolve_left l)
    have side {u t : X} (l : ¬ u.1 = true) (q : Q u t) : u.2 = t.2 :=
      q.elim (fun h => (l h.1).elim) (fun h => h.2)
    constructor
    · cases (inferInstance : Decidable (x.2 = k.2)) with
      | isTrue same =>
        exact .inl (fun t => ⟨fun h => .inr ⟨.inr (hit lx h),same.symm.trans (side lx h)⟩,
          fun h => .inr ⟨.inr (hit lk h),same.trans (side lk h)⟩⟩)
      | isFalse same => exact .inr (fun ⟨_,kt,xt⟩ => same ((side lx xt).trans (side lk kt).symm))
    intro t a
    have miss (h : t.1 = true) : False := by
      have kt := (common a h t).mp (.inl ⟨h,h⟩)
      have kk := (common a h k).mp (sym _ _ kt)
      exact lk (hit lk kk)
    exact ⟨fun h => (miss (hit lx h)).elim,fun h => (miss (hit lk h)).elim⟩
  let R (x t : X) := x.1 = true ∧ Q x t
  have code (x k : X) : PointReturn Q x k ↔ Contact.Row R x k := by
    have same (h : PointReturn Q x k) (hk : k.1 = true) : Contact.Row Q x k := by
      have kk : Q k k := .inl ⟨hk,hk⟩
      exact h.1.elim (fun r => r) (fun no =>
        (no ⟨k,kk,(h.2 k (.inl (fun _ => Iff.rfl))).mpr kk⟩).elim)
    have live {a b : X} (ab : Contact.Row Q a b) (ha : a.1 = true) : b.1 = true := by
      have bb := (ab b).mp (sym _ _ ((ab a).mp (.inl ⟨ha,ha⟩)))
      exact bb.elim (fun q => q.1) (fun q => q.1.elim (fun r => r) (fun r => r))
    constructor
    · intro h t
      exact ⟨fun a => ⟨live (common h.1 a.1) a.1,(common h.1 a.1 t).mp a.2⟩,
        fun b => ⟨live (fun i => (same h b.1 i).symm) b.1,(same h b.1 t).mpr b.2⟩⟩
    intro h
    cases hx : x.1 with
    | false =>
      have lx : ¬ x.1 = true := fun a => Bool.noConfusion (hx.symm.trans a)
      exact leaf lx (fun b => lx ((h (hub k)).mpr ⟨b,touch k⟩).1)
    | true =>
      have hk := ((h (hub x)).mp ⟨hx,touch x⟩).1
      have row : Contact.Row Q x k := fun t =>
        ⟨fun a => ((h t).mp ⟨hx,a⟩).2,fun b => ((h t).mpr ⟨hk,b⟩).2⟩
      exact ⟨.inl row,fun t _ => row t⟩
  refine ⟨X,Q,sym,fun x => ⟨hub x,touch x⟩,step_rows_fixed code,
    (false,false),(false,true),leaf (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h),?_⟩
  intro row
  have q := (row _).mp (touch (false,false))
  exact q.elim (fun h => Bool.noConfusion h.1) (fun h => Bool.noConfusion h.2)

#print axioms step_no_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
