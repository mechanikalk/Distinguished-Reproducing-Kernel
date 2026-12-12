import NativeLocalQuotient
import NativeLocalCloneControl

/-! The first axis and the second mark have unique representatives.
Every pair in any larger fibre can be exchanged without moving a mark.
This identifies the obstruction to rigidity on the original points. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Radial Grid)
open NativeCauchyScalars (imag)
variable {X : Type} {Q : X → X → Prop} {e f i x y : X}

def MarkedRigidity (Q : X → X → Prop) (e f i : X) :=
  ∀ r : Relabel Q Q, r.send e=e → r.send f=f → r.send i=i → r.send=id

def MarkedRowRigidity (Q : X → X → Prop) (e f i : X) :=
  ∀ r : Relabel Q Q, row Q (r.send e)=row Q e → row Q (r.send f)=row Q f →
    row Q (r.send i)=row Q i → r.send=id

namespace LocalData
variable (h : LocalData Q e f i)

private theorem transport {a b : X} (hx : Grid Q e f a b x) (eq : row Q x=row Q y) :
    Grid Q e f a b y := by
  obtain ⟨ha,hb,he,k,w,hk,hw,hs,hf⟩ := hx
  exact ⟨ha,hb,fun z hz => (he z hz).trans (row_eq.mp eq z),
    k,w,hk,hw,hs,fun z hz => (row_eq.mp eq z).symm.trans (hf z hz)⟩

include h

theorem axis_unique (hx : Radial Q e x) (eq : row Q y=row Q x) : y=x := by
  obtain ⟨o,ho⟩ := h.reflection.origin
  exact h.moves.grid.strip _ _ _ ho (transport (h.moves.on_axis hx ho) eq.symm)

theorem second_unique (eq : row Q y=row Q f) : y=f := by
  obtain ⟨o,ho⟩ := h.reflection.origin
  have he := h.moves.unit_from_reflection h.reflection
  have hy := transport (h.moves.mark_from_projection h.projection he ho) eq.symm
  by_cases hr : Radial Q f y
  · rcases hr with a|n
    · exact a.symm
    · exact h.moves.zero_unique
        (fun z hz => n ⟨z,(row_eq.mp eq z).mp hz,hz⟩)
        (fun z hz => n ⟨z,hz,(row_eq.mp eq z).mpr hz⟩)
  · obtain ⟨_,_,_,_,height⟩ := h.projection _ _ _ _ hy
      (fun a => hr a.2) (PencilMoves.zero_axis ho)
    have bottom := h.moves.on_axis (PencilMoves.zero_axis ho) ho
    have h₀ := height _ _ _ hy bottom (.inr (fun ⟨z,hz,_⟩ => ho z hz))
    have h₁ := height _ _ _ hy hy (.inl rfl)
    exact False.elim (he ((h₀.trans h₁.symm) ▸ ho))

theorem row_rigidity_iff : MarkedRowRigidity Q e f i ↔ MarkedRigidity Q e f i := by
  constructor
  · intro g r he hf hi
    exact g r (congrArg (row Q) he) (congrArg (row Q) hf) (congrArg (row Q) hi)
  · intro g r he hf hi
    obtain ⟨s,a,hs⟩ := h.moves.local_axis h.reflection h.projection h.sparse
    have hi' : Radial Q e i := hs ▸ a.radial imag
    exact g r (h.axis_unique (.inl rfl) he) (h.second_unique hf) (h.axis_unique hi' hi)

/-- Exchange representatives in a single fibre. Incidence symmetry
is derived from the local tests via the exact grid formula. -/
theorem exchange (eq : row Q x=row Q y) :
    ∃ r : Relabel Q Q, r.send x=y ∧ r.send y=x ∧
      (∀ z, z≠x → z≠y → r.send z=z) ∧ ∀ z, row Q (r.send z)=row Q z := by
  classical
  let u (z : X) := if z=x then y else if z=y then x else z
  have ux : u x=y := by simp [u]
  have uy : u y=x := by
    by_cases a : y=x
    · exact a ▸ (show u y=y by simp [u,a])
    · simp [u,a]
  have fixed (z) (a : z≠x) (b : z≠y) : u z=z := by simp [u,a,b]
  have twice (z) : u (u z)=z := by
    by_cases a : z=x
    · rw [a,ux,uy]
    by_cases b : z=y
    · rw [b,uy,ux]
    rw [fixed z a b,fixed z a b]
  have rows (z) : row Q (u z)=row Q z := by
    by_cases a : z=x
    · rw [a,ux,eq]
    by_cases b : z=y
    · rw [b,uy,eq]
    rw [fixed z a b]
  have respects (a b : X) : Q a b ↔ Q (u a) (u b) := by
    rw [← h.row_incidence,← h.row_incidence (u a),rows,rows]
  exact ⟨⟨u,fun {a b} he => (twice a).symm.trans ((congrArg u he).trans (twice b)),
    fun z => ⟨u z,twice z⟩,respects⟩,ux,uy,fixed,rows⟩

theorem rigidity_iff : MarkedRigidity Q e f i ↔ RowSeparation Q := by
  constructor
  · intro g x y hn eq _
    obtain ⟨r,hx,_,_,rows⟩ := h.exchange (row_eq.mpr eq)
    have hr := h.row_rigidity_iff.mpr g r (rows _) (rows _) (rows _)
    exact hn ((congrFun hr x).symm.trans hx)
  · intro sep r he hf hi
    have j := TransferBook.joint_chart.mpr (local_chart.mp ⟨sep,h⟩)
    obtain ⟨_,_,_,_,unique⟩ := j.rigid j
    exact (unique r he hf hi).trans (unique (identityRelabel Q) rfl rfl rfl).symm

theorem row_rigidity_separation : MarkedRowRigidity Q e f i ↔ RowSeparation Q :=
  h.row_rigidity_iff.trans h.rigidity_iff

end LocalData

namespace Clone
variable (C : ChartMap Q)

private theorem single {u v : Option X} (eq : collapse C u=collapse C v)
    (hne : collapse C u≠C.D) : u=v := by
  cases u with
  | none => exact False.elim (hne rfl)
  | some x =>
    cases v with
    | none => exact False.elim (hne eq)
    | some y => exact congrArg some eq

/-- An old symmetry lifts precisely when it preserves the doubled
corner. No other fibre can accommodate the two images. -/
theorem lift_iff (r : Relabel Q Q) :
    (∃ u : Relabel (relation C) (relation C),
      ∀ x, collapse C (u.send x)=r.send (collapse C x)) ↔ r.send C.D=C.D := by
  constructor
  · rintro ⟨u,hu⟩
    by_cases h : r.send C.D=C.D
    · exact h
    have eq := (hu none).trans (hu (some C.D)).symm
    have impossible := u.inj (single C eq (fun he => h ((hu none).symm.trans he)))
    cases impossible
  · intro h
    refine ⟨extend C r h,fun x => ?_⟩
    cases x
    · exact h.symm
    · rfl

theorem not_rigid : ¬ MarkedRigidity (relation C) (some C.E) (some C.F)
    (some (C.axisPoint imag)) := by
  have h : LocalData (relation C) (some C.E) (some C.F) (some (C.axisPoint imag)) :=
    ⟨moves C,reflection C,projection C,sparse C⟩
  exact fun g => not_separated C (h.rigidity_iff.mp g)

end Clone

#print axioms LocalData.axis_unique
#print axioms LocalData.second_unique
#print axioms LocalData.exchange
#print axioms LocalData.rigidity_iff
#print axioms LocalData.row_rigidity_separation
#print axioms Clone.lift_iff
#print axioms Clone.not_rigid
end Concise.NativeIncidenceDiagram
