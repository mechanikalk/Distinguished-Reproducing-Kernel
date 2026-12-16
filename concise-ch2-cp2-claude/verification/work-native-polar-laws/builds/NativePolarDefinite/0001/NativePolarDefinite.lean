import NativePolarNull
import NativePolarSequences
import NativePolarCommutation

/-! The recovery checks already imply the polarity restrictions used
in the two-coordinate argument. The multiplication and nonvanishing
tests need sequence readings only at endpoints of radial incidences. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Radial Times Conjugate Pairing Origin)
open NativeCauchyScalars (Sequence sequenceConstant sequenceMul sequenceStar sequenceAdd)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X}
variable (h : Three Q e f i)
include h

theorem edge_reached : MeetsEdges Q e f i :=
  (h.point.code_arithmetic.drawing_tests h.point.limits).2

theorem reached_conjugate (hx : Reached Q e f i x) (ht : Conjugate Q e f x y) :
    Reached Q e f i y := by
  obtain ⟨a,ha⟩ := reached_tracks.mp hx
  obtain ⟨_,hs,he⟩ := h.track_star ha
  have d := h.ground.2
  exact d.reflection.functional d.moves.grid d.reflection.origin d.moves.make he ht ▸
    reached_tracks.mpr ⟨_,hs⟩

theorem reached_commute (hx : Reached Q e f i x) (hy : Reached Q e f i y)
    (ht : Times Q e f x y z) : Times Q e f y x z := by
  obtain ⟨a,ha⟩ := reached_tracks.mp hx
  obtain ⟨b,hb⟩ := reached_tracks.mp hy
  obtain ⟨_,hu,u⟩ := h.track_mul ha hb
  obtain ⟨_,hv,v⟩ := h.track_mul hb ha
  have d := h.ground.2
  have eq := h.track_unique hv hu (fun n => NativeGaussianRational.mul_comm _ _)
  exact eq.trans ((d.moves.full_rays d.reflection d.projection).single u ht) ▸ v

theorem mul_comm (ht : Times Q e f x y z) : Times Q e f y x z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  exact p.transfer_commute r s h.no_box (Reached Q e f i) h.reached_conjugate
    h.edge_reached h.reached_commute ht

theorem track_nonzero {a : Sequence} (ha : Tracks Q e f i a x)
    (unit : ∃ b : Sequence, ∀ n, a.values n * b.values n = 1) : ¬ Origin Q x := by
  obtain ⟨b,hb⟩ := unit
  obtain ⟨_,hr⟩ := h.track_total b
  obtain ⟨_,hc,prod⟩ := h.track_mul ha hr
  have eq := h.track_unique hc Written.one.tracks hb
  obtain ⟨_,p,r,s,_⟩ := h.ground
  exact (p.factors_nonzero r s prod (eq.symm ▸ p.unit_from_reflection r)).1

/-- Self-incidence on the radial would give a sequence of finite
readings with a uniformly invertible denominator tending to zero. -/
theorem no_radial_loop (x : X) (hx : Radial Q e x) : ¬ Q x x := by
  intro loop
  have w := (h.edge_reached x x hx hx loop).elim id id
  obtain ⟨a,ha⟩ := reached_tracks.mp w
  obtain ⟨_,hs,conj⟩ := h.track_star ha
  obtain ⟨_,hn,prod⟩ := h.track_mul ha hs
  obtain ⟨_,ht,add⟩ := h.track_add Written.one.tracks hn
  obtain ⟨_,m,o,ho,op⟩ := (conj.2.2 x hx).mp loop
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain rfl := (p.full_rays r s).single m prod
  exact h.track_nonzero ht (polar_sequence a) ((p.single ho op add) ▸ ho)

theorem anisotropy (hz : Pairing Q e f x x z) : Origin Q z ↔ Origin Q x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  exact p.diagonal_origin r s h.no_box h.mul_comm h.no_radial_loop hz

theorem diagonal (x : X) :
    ∃ z, Pairing Q e f x x z ∧ (Origin Q z ↔ Origin Q x) ∧
      ∀ w, Pairing Q e f x x w → w=z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨z,hz⟩ := p.pairing_exists r s x x
  exact ⟨z,hz,h.anisotropy hz,fun _ hw => p.pairing_unique r s hw hz⟩

#print axioms mul_comm
#print axioms no_radial_loop
#print axioms anisotropy
#print axioms diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Three
