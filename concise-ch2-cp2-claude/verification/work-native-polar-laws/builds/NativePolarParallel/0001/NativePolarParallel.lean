import NativePolarEvaluation

/-! Normal tests vanish in the given direction. Parallelism means
agreement on those tests. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Pairing Grid Plus Times Conjugate AddPoint)
open NativeJointOperatorScalarsCore (PointGroup)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d k t : X} {G : PointGroup X}
namespace PolarEvaluation
variable (h : PolarEvaluation Q e f i G)
local notation "P" => h.val
local notation "O" => G.zero
local notation "m" => G.neg e
local notation "p" => h.moves
local notation "r" => h.mirror
local notation "s" => h.project
local notation "B" => h.no_box
local notation "g" => h.group
include h

theorem hit (nx : x≠O) : ∃ k, Q x k := by
  apply Classical.byContradiction
  exact fun bad => nx ((h.group.1 _).mp (fun k hk => bad ⟨k,hk⟩))

theorem unit_data : Radial Q e m ∧ m≠O := by
  obtain ⟨_,ht⟩ := h.moves.solve h.group.zero (.inl rfl) (zero_axis h.group.zero)
  have eq := G.add_left_cancel ((h.add ht).trans (G.add_neg e).symm)
  refine ⟨eq ▸ ((h.moves.vertical h.group.zero).mpr ht).axes.2.1,fun hz => ?_⟩
  exact h.moves.unit_from_reflection r ((h.group.1 _).mpr ((G.add_zero e).symm.trans
    ((congrArg (G.add e) hz.symm).trans (G.add_neg e))))

theorem normal_forward (n : Normal Q x k) : P x k=O := by
  apply Classical.byContradiction
  intro ne
  have nz := fun hz => ne ((h.group.1 _).mp hz)
  obtain ⟨u,ur,_,_,ux,_⟩ := h.moves.two_sided_inverse r s B (h.axis x k) nz
  obtain ⟨t,tu⟩ := h.moves.product_exists r s h.unit_data.1 ur
  obtain ⟨y,hy⟩ := h.left_scale x (product_axis tu)
  have eq := h.moves.mul_assoc r s B tu ux (hy k) (h.moves.times_one r h.unit_data.1)
  by_cases he : t=e
  · exact n x (.inl rfl) ((h.edge x k).mpr
      (((h.moves.full_rays r s).single (h.moves.one_times (h.axis x k)) (he ▸ hy k)).trans eq))
  apply n y _ ((h.edge y k).mpr eq)
  right
  rintro ⟨j,hx,hj⟩
  have tm : Times Q e f t m m := (h.edge x j).mp hx ▸ (h.edge y j).mp hj ▸ hy j
  exact he (h.moves.right_cancel r s B (fun hz => h.unit_data.2 ((h.group.1 _).mp hz))
    tm (h.moves.one_times h.unit_data.1))

theorem tune (nz : P x k≠O) (ha : Radial Q e a) :
    ∃ j, P x j=a ∧ (∀ y, P y k=O → P y j=O) ∧
      ∀ y, a≠O → P y j=P x j → P y k=P x k := by
  obtain ⟨t,tr,ht,_⟩ := h.moves.divide s (h.axis x k) (fun hz => nz ((h.group.1 _).mp hz)) ha
  obtain ⟨j,hj⟩ := h.right_scale k tr
  refine ⟨j,(h.moves.full_rays r s).single (hj x) ht,?_,?_⟩
  · intro y hy
    apply (h.group.1 _).mp
    intro z hz
    exact (h.moves.factors_nonzero r s (hj y) (fun h => h z hz)).1 ((h.group.1 _).mpr hy)
  · intro y hn eq
    exact h.moves.right_cancel r s B (h.moves.factors_nonzero r s ht (fun hz => hn ((h.group.1 _).mp hz))).2
      (eq ▸ hj y) (hj x)

theorem normal_iff (nx : x≠O) : Normal Q x k ↔ P x k=O := by
  refine ⟨h.normal_forward,fun hz y hr hy => ?_⟩
  have ym := (h.edge _ _).mp hy
  obtain ⟨l,hl⟩ := h.hit nx
  obtain ⟨_,ht⟩ := h.moves.solve h.group.zero (h.axis y l) h.unit_data.1
  obtain ⟨j,hj,zero,_⟩ := h.tune (ym ▸ h.unit_data.2 : P y k≠O)
    ((h.moves.vertical h.group.zero).mpr ht).axes.2.1
  rcases hr with eq|bad
  · exact h.unit_data.2 (ym.symm.trans (eq ▸ hz))
  · apply bad
    refine ⟨G.add l j,(h.edge _ _).mpr ?_,(h.edge _ _).mpr ?_⟩
    · rw [h.plus_right,zero _ hz,G.add_zero]
      exact (h.edge _ _).mp hl
    · rw [h.plus_right,hj,h.add ht]

theorem parallel_iff (nx : x≠O) :
    Parallel Q x y z ↔ ∀ k, P x k=O → P y k=P z k := by
  constructor
  · intro a k hk
    have test {u v : X} (f : Parallel Q x u v) (nu : P u k≠O) : P u k=P v k := by
      obtain ⟨j,hj,zero,inj⟩ := h.tune nu h.unit_data.1
      have vj := (f j ((h.normal_iff nx).mpr (zero x hk))).mp ((h.edge u j).mpr hj)
      exact (inj v h.unit_data.2 (((h.edge _ _).mp vj).trans hj.symm)).symm
    by_cases b : P y k=O
    · by_cases c : P z k=O
      · exact b.trans c.symm
      · exact (test (fun j hj => (a j hj).symm) c).symm
    · exact test a b
  · intro a k hk
    exact (h.edge _ _).trans ((a k (h.normal_forward hk)).symm ▸ (h.edge z k).symm)

theorem shift (x y : X) : Parallel Q x y (G.add x y) := by
  intro k hk
  rw [h.edge,h.edge,h.plus_left,h.normal_forward hk,G.zero_add]

#print axioms normal_forward
#print axioms tune
#print axioms normal_iff
#print axioms parallel_iff
#print axioms shift
end PolarEvaluation
end Concise.NativeIncidenceDiagram
