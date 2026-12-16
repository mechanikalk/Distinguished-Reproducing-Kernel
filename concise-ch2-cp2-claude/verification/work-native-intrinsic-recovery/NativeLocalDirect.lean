import NativeLocalRecovery
import NativeLocalValues
import NativeLocalMetric

/-! Three conditional checks suffice. A rectangle would exhibit a
fork, whose repair supplies the grid. Its repair supplies point
ground, which excludes rectangles. Repairing that exclusion now
supplies the simultaneous inputs for division and measurement. -/
set_option genInjectivity false
set_option maxHeartbeats 3100000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof (Interpretation Holds Rule)
open NativeIncidencePlane (Origin Radial Times Inverse Plus Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i : X} {V : Interpretation}

def Restore (V : Interpretation) (n : Nat) :=
  V n → ∃ xs, n ∉ xs ∧ Holds V xs ∧ LocalCheck.check rules (xs,[n]) [n]=true

def Three (Q : X → X → Prop) (e f i : X) :=
  let V := meaning Q e f i
  Restore V 15 ∧ Restore V 1 ∧ Restore V 14

private theorem needs (n : Nat) (xs : List Nat)
    (tab : LocalCheck.fetch rules n=some (xs,n)) (h : Restore V n) (hv : V n) :
    Holds V xs := by
  obtain ⟨ys,_,hy,hp⟩ := h hv
  unfold LocalCheck.check at hp
  rw [LocalCheck.run,tab] at hp
  cases ht : LocalCheck.includes ys xs with
  | false =>
    change (match (if LocalCheck.includes ys xs then some (n :: ys) else none) with
      | none => false | some zs => LocalCheck.includes zs [n])=true at hp
    rw [ht] at hp
    exact Bool.noConfusion hp
  | true => exact fun j hj => hy j (LocalCheck.includes_iff.mp ht j hj)

private theorem restart (h : LocalCheck.Supported rules V) (n : Nat) : Restore V n := by
  intro hv
  obtain ⟨r,hr,rfl,hp⟩ := h n hv
  have missing : LocalCheck.present r.2 r.1=false := by
    unfold rules at hr
    repeat' (cases hr <;> first | rfl | rename_i hr)
  refine ⟨r.1,fun h => Bool.noConfusion (missing.symm.trans (LocalCheck.present_iff.mpr h)),hp,?_⟩
  unfold rules at hr
  repeat' (cases hr <;> first | rfl | rename_i hr)

theorem Repairs.three (h : Repairs Q e f i) : Three Q e f i :=
  let g := restart (LocalCheck.supported_of_single h)
  ⟨g 15,g 1,g 14⟩

theorem Three.no_box (h : Three Q e f i) : ¬ Box Q := by
  have reject (fork : Fork Q) : ¬ Box Q := by
    have grid := needs 15 [1,2,3,4,5] rfl h.1 fork 1 (.head _)
    have point : PointGround Q e f i := needs 1 [16] rfl h.2.1 grid 16 (.head _)
    exact point.noBox
  intro b
  exact reject (box_fork b) b

theorem Three.ground (h : Three Q e f i) : LocalGround Q e f i := by
  have t := needs 14 [0,1,2,3,4,5,6,7] rfl h.2.2 h.no_box
  exact ⟨t 0 (.head _),⟨t 1 (LocalCheck.present_iff.mp rfl),t 2 (LocalCheck.present_iff.mp rfl),
    t 3 (LocalCheck.present_iff.mp rfl),t 4 (LocalCheck.present_iff.mp rfl)⟩,
    t 5 (LocalCheck.present_iff.mp rfl),t 6 (LocalCheck.present_iff.mp rfl),
    t 7 (LocalCheck.present_iff.mp rfl)⟩

theorem Three.point (h : Three Q e f i) : PointGround Q e f i :=
  needs 1 [16] rfl h.2.1 h.ground.2.moves.grid 16 (.head _)

theorem Three.fork (h : Three Q e f i) : Fork Q :=
  h.ground.2.moves.fork h.ground.2.reflection

theorem Three.inverse (h : Three Q e f i) (x : X) (hx : Radial Q e x) :
    ¬ Origin Q x ↔ ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ Times Q e f x y e ∧
      Times Q e f y x e ∧ (∀ w, Inverse Q e f x w ∨ Inverse Q e f w x → w=y) ∧
      ∀ b c d, Times Q e f y b c → Times Q e f x c d → b=d := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  constructor
  · intro hn
    obtain ⟨y,hy,ny,t,u,eq⟩ := p.two_sided_inverse r s h.no_box hx hn
    exact ⟨y,hy,ny,t,u,eq,fun _ _ _ => p.undo r s h.no_box t⟩
  · rintro ⟨_,_,_,t,_⟩
    exact (p.factors_nonzero r s t (p.unit_from_reflection r)).1

theorem Three.norm (h : Three Q e f i) (x : X) (hx : Radial Q e x) :
    ∃ z, Pairing Q e f x x z ∧ (Origin Q z ↔ Origin Q x) ∧
      ∀ w, Pairing Q e f x x w → w=z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨z,hz⟩ := p.pairing_exists r s x x
  exact ⟨z,hz,p.axis_anisotropy r s hx hz,fun _ hw => p.pairing_unique r s hw hz⟩

theorem Three.measure (h : Three Q e f i) (s : Bool) (x y : X) :
    MetricDomain Q e f s x y ↔ ∃ q t, Quadrance Q e f s x y q ∧ Spread Q e f s x y t ∧
      Plus Q e f q t e ∧ (∀ u, Quadrance Q e f s x y u → u=q) ∧
      ∀ v, Spread Q e f s x y v → v=t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  constructor
  · intro hd
    obtain ⟨q,t,m⟩ := (p.metric_iff r pr s x y).mp hd
    refine ⟨q,t,⟨t,m⟩,⟨q,m⟩,p.metric_complement r m,?_,?_⟩
    · rintro _ ⟨_,u⟩
      exact (p.metric_unique r pr u m).1
    · rintro _ ⟨_,v⟩
      exact (p.metric_unique r pr v m).2
  · rintro ⟨q,_,hq,_⟩
    exact (p.quadrance_iff r pr s x y).mpr ⟨q,hq⟩

/-- Recover the cluster tests by combining sparse observations with
the conjugation clause recovered at the point level. This bypasses
the scalar comparison proof of conjugate continuity. -/
theorem Three.full (h : Three Q e f i) : Full (meaning Q e f i) := by
  obtain ⟨sep,g⟩ := h.ground
  have p := h.point
  have c : ClusterTests Q e f i :=
    ⟨g.sparse.thin,g.sparse.plus,g.sparse.times,p.limits.conjugate,g.sparse.hit⟩
  have ray := g.moves.full_rays g.reflection g.projection
  intro n
  refine ⟨outside n,fun hn => ?_⟩
  repeat' first
    | exact False.elim (Nat.not_lt_zero n hn)
    | (rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he|_
       · subst n
         first | exact p | exact h.fork | exact h.no_box | exact p.limits | exact p.integers
               | exact c | exact p.units | exact p.finite | exact ray | exact g.sparse
               | exact g.projection | exact g.reflection | exact g.moves.shear | exact g.moves.rise
               | exact g.moves.diagonal | exact p.grid | exact sep
       clear hn; rename_i hn)

theorem three_iff : Three Q e f i ↔ Repairs Q e f i :=
  ⟨fun h => repairs_full.mpr h.full,Repairs.three⟩

theorem three_equation : Three Q e f i ↔ Equation (meaning Q e f i) :=
  three_iff.trans repairs_equation

theorem Three.certified (h : Three Q e f i) :
    NativeClosureProof.Models (meaning Q e f i) rules ∧ LocalCheck.Delete rules (meaning Q e f i) :=
  certified_iff.mpr (three_equation.mp h)

theorem three_chart : Three Q e f i ↔ MarkedChart Q e f i :=
  three_iff.trans repairs_chart

#print axioms Three
#print axioms Repairs.three
#print axioms Three.no_box
#print axioms Three.ground
#print axioms Three.point
#print axioms Three.fork
#print axioms Three.inverse
#print axioms Three.norm
#print axioms Three.measure
#print axioms Three.full
#print axioms three_iff
#print axioms three_equation
#print axioms Three.certified
#print axioms three_chart
end Concise.NativeIncidenceDiagram.LocalBook
