import NativePolarParallel

/-! Two nonradial directions admit a common polar. If all tests
annihilating the first direction also annihilated the second, this
common polar would force equality on every test. -/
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

theorem faithful (eq : ∀ k, P x k=P y k) : x=y := by
  have same (k) : Q x k ↔ Q y k := by rw [h.edge,h.edge,eq]
  obtain ⟨_,_,hx⟩ := h.moves.grid.cover x
  obtain ⟨ha,hb,he,j,l,hj,hl,hs,hf⟩ := hx
  exact h.moves.grid_unique r s B ⟨ha,hb,he,j,l,hj,hl,hs,hf⟩
    ⟨ha,hb,fun z hz => (he z hz).trans (same z),
      j,l,hj,hl,hs,fun z hz => (same z).symm.trans (hf z hz)⟩

theorem diff_zero (x u v : X) : P x (G.add u (G.neg v))=O ↔ P x u=P x v := by
  have a : G.Additive (P x) := h.plus_right x
  rw [h.plus_right,G.additive_neg a]
  exact ⟨fun he => G.add_right_cancel (he.trans (G.add_neg _).symm),
    fun he => by rw [he,G.add_neg]⟩

omit h in
theorem common (hn : ¬ Radial Q x y) : ∃ k, Q x k ∧ Q y k :=
  Classical.byContradiction fun bad => hn (.inr bad)

theorem nonzero (hn : ¬ Radial Q x y) : x≠O ∧ y≠O :=
  ⟨fun eq => hn (.inr (fun ⟨_,hx,_⟩ => h.group.zero _ (eq ▸ hx))),
   fun eq => hn (.inr (fun ⟨_,_,hy⟩ => h.group.zero _ (eq ▸ hy)))⟩

theorem separate (hn : ¬ Radial Q x y) : ∃ k, P x k=O ∧ P y k≠O := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,hx,hy⟩ := common hn
  have same := ((h.edge x u).mp hx).trans ((h.edge y u).mp hy).symm
  apply hn
  left
  apply h.faithful
  intro k
  have nz : ¬ Origin Q (P x u) := fun hz => h.unit_data.2
    (((h.edge _ _).mp hx).symm.trans ((h.group.1 _).mp hz))
  obtain ⟨t,ht,prod,_⟩ := h.moves.divide s (h.axis x u) nz (h.axis x k)
  obtain ⟨j,hj⟩ := h.right_scale u ht
  have xj := (h.moves.full_rays r s).single (hj x) prod
  have yj := (h.moves.full_rays r s).single (same ▸ hj x) (hj y)
  have eq : P y (G.add j (G.neg k))=O := Classical.byContradiction fun ne =>
    bad ⟨_,(h.diff_zero _ _ _).mpr xj,ne⟩
  exact xj.symm.trans (yj.trans ((h.diff_zero _ _ _).mp eq))

theorem crossing (hn : ¬ Radial Q x y) (a : Parallel Q x u v) (b : Parallel Q y u v) :
    u=v := by
  obtain ⟨k,hx,hy⟩ := h.separate hn
  have no := h.nonzero hn
  apply h.faithful
  intro j
  obtain ⟨l,hl,hz,_⟩ := h.tune hy (h.axis y j)
  have ul := (h.parallel_iff no.1).mp a l (hz _ hx)
  have eq := (h.parallel_iff no.2).mp b _ ((h.diff_zero _ _ _).mpr hl)
  rw [h.plus_right,h.plus_right,ul] at eq
  have u' : G.Additive (P u) := h.plus_right u
  have v' : G.Additive (P v) := h.plus_right v
  rw [G.additive_neg u',G.additive_neg v'] at eq
  have neg := G.add_left_cancel eq
  exact (G.neg_neg _).symm.trans ((congrArg G.neg neg).trans (G.neg_neg _))

theorem independent (nx : x≠O) : ∃ d, ¬ Radial Q x d := by
  by_cases ax : Radial Q e x
  · have er : Radial Q e e := .inl rfl
    obtain ⟨u,hu,xu⟩ := h.moves.radial_hit r s ax (fun ho => nx ((h.group.1 _).mp ho))
    obtain ⟨v,hv,ev⟩ := h.moves.radial_hit r s er (h.moves.unit_from_reflection r)
    obtain ⟨k,hk⟩ := h.moves.make _ _ hu hv
    obtain ⟨l,hl⟩ := h.moves.make _ _ hv hu
    have xk := h.moves.grid.reverse _ _ ax ((hk.2.2.1 _ ax).mp (h.moves.grid.reverse _ _ hu xu))
    have el := h.moves.grid.reverse _ _ er ((hl.2.2.1 _ er).mp (h.moves.grid.reverse _ _ hv ev))
    have hf := (h.moves.full_rays r s).mark _ h.group.zero
    have fk := h.moves.grid.swap _ _ _ _ _ _ _ _ (h.moves.on_axis er h.group.zero) hl hf hk (.inl h.group.zero) el
    refine ⟨f,fun radial => ?_⟩
    have eq := radial.resolve_right (fun bad => bad ⟨k,xk,fk⟩)
    have zero := (h.moves.point_labels r (eq ▸ h.moves.on_axis ax h.group.zero : Grid Q e f x O f) hf).2
    exact h.moves.unit_from_reflection r (zero ▸ h.group.zero)
  · exact ⟨e,fun t => ax (t.elim (fun eq => .inl eq.symm)
      (fun bad => .inr (fun ⟨_,a,b⟩ => bad ⟨_,b,a⟩)))⟩

#print axioms faithful
#print axioms crossing
#print axioms independent
end PolarEvaluation
end Concise.NativeIncidenceDiagram
