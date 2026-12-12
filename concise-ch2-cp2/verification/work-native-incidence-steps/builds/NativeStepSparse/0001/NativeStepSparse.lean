import NativeStepLimit
import NativeStepReflection
import NativeStepTransfer

/-! Reflection carries both norm diagrams and each real tolerance to
its image. Thus conjugation preserves limits. The zero row and diagonal
transversality separate limits using only the addition graph. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Numeral Radial Conjugate Plus Times)
open NativeCauchyScalars (sequenceConstant)
variable {X : Type} {Q : X → X → Prop} {e f i x y o : X} {a b : Nat → X}

/-- Only the two binary graphs are tested. There is no continuity
condition on conjugation in the observations. -/
structure SparseTests (Q : X → X → Prop) (e f i : X) : Prop where
  thin : ∀ {a}, PointRapid Q e f i a → PairCluster Q e f i a
  plus : PointGraph Q e f i (Plus Q e f)
  times : PointGraph Q e f i (Times Q e f)
  hit : ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    PointReached Q e f i x ∨ PointReached Q e f i y

theorem PointGround.sparse (h : PointGround Q e f i) : SparseTests Q e f i :=
  ⟨h.clusters.thin,h.limits.plus,h.limits.times,h.limits.hit⟩

namespace SparseTests
variable (h : SparseTests Q e f i) (p : PencilMoves Q e f)
    (d : LeanDrawings Q e f i) (u : UnitSteps Q e f)

private def phase : Nat → Bool
  | .zero => true
  | .succ n => !(phase n)

private def pulse (o e : X) (n : Nat) := if phase n then o else e

include h p

/-- A rapid drawing of radial points stays radial, with a unique
limit, as soon as the origin has a constant rapid drawing. -/
theorem separate (ho : Origin Q o) (hz : PointRapid Q e f i (fun _ => o))
    (ha : PointRapidTo Q e f i a x) (hy : PointTends Q e f i a y)
    (axis : ∀ n, Radial Q e (a n)) : Radial Q e x ∧ x=y := by
  have zero : PointRapidTo Q e f i (fun _ => o) o :=
    ⟨hz,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩
  have eq (n) := p.plus_zero (axis n) ho
  have hx := h.plus ha zero ha eq
  exact ⟨hx.1,p.single ho hx (h.plus ha zero ⟨ha.1,hy⟩ eq)⟩

include d u

/-- Break the apparent dependence on the code arithmetic. A cycle
already gives a rapid drawing of the origin and of the alternating
pair, so separation applies before any code comparison theorem. -/
theorem apart : ∀ (n : Nat) x, Numeral Q e f n.succ x → ¬ Origin Q x := by
  intro n o hn ho
  have binary := ClusterTests.cycle_rapid p.grid d u hn ho
  obtain ⟨φ,z,_,hz⟩ := h.thin (binary (pulse o e)
    (fun m => by unfold pulse; split; exact .inl rfl; exact .inr rfl))
  have hit (x : X) (hx : x=o ∨ x=e) (ax : Radial Q e x) : x=z := by
    have hr := binary (fun _ => x) (fun _ => hx)
    refine (h.separate p ho (binary (fun _ => o) (fun _ => .inl rfl))
      ⟨hr,fun _ _ => ⟨0,fun _ _ => .inl rfl⟩⟩ (y:=z) ?_ (fun _ => ax)).2
    intro c hc
    obtain ⟨m,hm⟩ := hz c hc
    obtain ⟨y,hy⟩ := u.draw (Int.ofNat m)
    obtain ⟨a,b⟩ := hm m ⟨y,hy,y,hy,.inl rfl⟩
    have he : x=pulse o e (φ m) ∨ x=pulse o e (φ m).succ := by
      unfold pulse
      rw [phase]
      cases phase (φ m) with
      | true => exact hx
      | false => exact hx.symm
    exact ⟨m,fun _ _ => he.elim (fun t => t.symm ▸ a) (fun t => t.symm ▸ b)⟩
  exact d.unit (((hit o (.inl rfl) (PencilMoves.zero_axis ho)).trans
    (hit e (.inr rfl) (.inl rfl)).symm) ▸ ho)

theorem integers : IntegerSteps Q e f :=
  ⟨u.draw,h.apart p d u,u.plus_zero,u.plus_step,u.times_zero,u.times_step⟩

omit h p d u in
theorem move_norm (r : Relabel Q Q) (he : r.send e=e) (hf : r.send f=f)
    (hn : NormGraph Q e f x y) : NormGraph Q e f (r.send x) (r.send y) := by
  obtain ⟨t,ht,hy⟩ := hn
  have a := (r.conjugate _ _ _ _).mp ht
  have b := (r.times _ _ _ _ _).mp hy
  rw [he,hf] at a b
  exact ⟨_,a,b⟩

omit h p u in
theorem move_tolerance (r : Relabel Q Q) (he : r.send e=e) (hf : r.send f=f)
    (image : ∀ w z, Conjugate Q e f w z → z=r.send w)
    {ε : Rat} (hn : Near Q e f i x y ε) : Near Q e f i (r.send x) (r.send y) ε := by
  obtain ⟨v,s,w,t,z,hv,hs,ht,hp,hz⟩ := hn
  have h₁ := (r.difference _ _ _ _ _).mp hv
  have h₂ := (r.plus _ _ _ _ _).mp hp
  rw [he,hf] at h₁ h₂
  obtain ⟨k,hk,hc⟩ := d.conjugate hz
  rw [NativeGaussianRational.star_ofRat,image _ _ hc] at hk
  exact ⟨_,_,_,_,_,h₁,move_norm r he hf hs,move_norm r he hf ht,h₂,hk⟩

theorem conjugate (reflection : Reflection Q e f i)
    (ha : PointRapidTo Q e f i a x) (hb : PointRapidTo Q e f i b y)
    (hs : ∀ n, Conjugate Q e f (a n) (b n)) : Conjugate Q e f x y := by
  obtain ⟨r,he,hf,_,hpol⟩ := reflection
  have graph := Reflection.graph p.grid d.origin p.make r he hpol
  have image (w z) (hw : Conjugate Q e f w z) := ((graph _ _).mp hw).2
  have codes := (h.integers p d u).code_arithmetic
  obtain ⟨o,ho⟩ := d.origin
  have atZero : DrawsTo Q e f i (fun _ => o) o :=
    drawsTo_iff.mpr ⟨sequenceConstant 0,fun _ => Written.zero ho,stationary _⟩
  obtain ⟨_,_,hr⟩ := atZero.1.rapid_subsequence
  have hz := (codes.rapid_agreement i (fun _ => o)).mpr hr
  have hx := (h.separate p ho hz ha ha.2 (fun n => (hs n).1)).1
  refine (graph _ _).mpr ⟨hx,(h.separate p ho hz hb ?_ (fun n => (hs n).2.1)).2⟩
  apply (codes.tends _ _ _).mpr
  apply tends_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := tends_iff.mp ((codes.tends _ _ _).mp ha.2) ε hε
  refine ⟨N,fun n hn => ?_⟩
  rw [image _ _ (hs n)]
  exact (hN _ hn).imp (congrArg r.send) (move_tolerance d r he hf image)

omit d u in
theorem clusters (r : Reflection Q e f i) (d : LeanDrawings Q e f i) (u : UnitSteps Q e f) :
    ClusterTests Q e f i :=
  ⟨h.thin,h.plus,h.times,fun a b => h.conjugate p d u r a b,h.hit⟩

end SparseTests

#print axioms SparseTests
#print axioms PointGround.sparse
#print axioms SparseTests.separate
#print axioms SparseTests.apart
#print axioms SparseTests.integers
#print axioms SparseTests.move_norm
#print axioms SparseTests.move_tolerance
#print axioms SparseTests.conjugate
#print axioms SparseTests.clusters
end Concise.NativeIncidenceDiagram
