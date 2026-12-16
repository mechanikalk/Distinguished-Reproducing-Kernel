import NativeFlowSampleRoot

/-! Sample the conjugate, norm and its translate on common indices.
The moving-root construction may then sample its two endpoints again. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Plus Times Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b : X}
variable {C D E : Nat → GaussianCode} {U V W : Nat → X}

theorem Sample.step (sm : Sample Q e f i) (h : Three Q e f i)
    (lim : PointRapidTo Q e f i U x) (enc : Realizes Q e f i C U)
    (ontime : OnTime (fun n => size (C n)) (fun n => den (C n)))
    (nx : NormGraph Q e f x a) (inc : Plus Q e f e a b)
    (rapid : RapidCode Q e f C) :
    ∃ (s : Nat → Nat) (W : Nat → X), (∀ n, n ≤ s n) ∧
      PointRapidTo Q e f i W b ∧ Realizes Q e f i (fun n => stepCode (C (s n))) W := by
  have star : RapidCode Q e f (fun n => starCode (C n)) :=
    fun k r s a b => star_near h (rapid k r s a b)
  have norm : RapidCode Q e f (fun n => normCode (C n)) :=
    real_speed h (fun n => den_pos (C n)) ontime
  have step : RapidCode Q e f (fun n => stepCode (C n)) :=
    real_speed h (fun n => den_pos (C n)) ontime.shift
  obtain ⟨s,P,R,W,late,p,r,w⟩ := sm.triple star norm step
  obtain ⟨_,m,t,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := t.origin
  have each (n : Nat) : Conjugate Q e f (U (s n)) (P n) ∧
      Times Q e f (P n) (U (s n)) (R n) ∧ Plus Q e f e (R n) (W n) := by
    have g := enc (s n)
    obtain ⟨_,v⟩ := norm_of_axis h ((Form.at_code h).mpr g).axis
    obtain ⟨_,add⟩ := m.sum_exists ho (.inl rfl) (norm_output v)
    have er := h.code_unique (norm_draw h g v) (r n)
    have ew := h.code_unique (step_draw h g v add) (w n)
    obtain ⟨_,conj,mul⟩ := v
    have ep := h.code_unique (star_draw h g conj) (p n)
    exact ⟨ep ▸ conj,ep ▸ er ▸ mul,er ▸ ew ▸ add⟩
  obtain ⟨_,pl⟩ := (star.later s late).finish h p
  obtain ⟨_,rl⟩ := (norm.later s late).finish h r
  obtain ⟨_,wl⟩ := (step.later s late).finish h w
  have source := Root.reindex h lim s late
  have conjugate := h.point.limits.conjugate source pl (fun n => (each n).1)
  have times := h.point.limits.times pl source rl (fun n => (each n).2.1)
  have plus := h.point.limits.plus (rapid_unit h) rl wl (fun n => (each n).2.2)
  obtain ⟨_,cx,mul⟩ := nx
  obtain rfl := t.functional m.grid t.origin m.make conjugate cx
  obtain rfl := (m.full_rays t pr).single times mul
  exact ⟨s,W,late,m.single ho plus inc ▸ wl,w⟩

theorem sample_square (h : Three Q e f i) (sm : Sample Q e f i)
    (lim : PointRapidTo Q e f i U x) (nx : NormGraph Q e f x a) (inc : Plus Q e f e a b) :
    ∃ y, Conjugate Q e f y y ∧ Times Q e f y y b := by
  obtain ⟨C,enc,xc⟩ := to_arrive h lim
  obtain ⟨F,m⟩ := norm_speed h xc.1
  have start := Root.reindex h lim (skip F) (skip_ge F)
  obtain ⟨s,W,late,wl,w⟩ := sm.step h start (fun n => enc (skip F n)) (resample m)
    nx inc (xc.1.later _ (skip_ge F))
  let p := fun n => skip F (s n)
  have ge (n : Nat) : n ≤ p n := Nat.le_trans (late n) (skip_ge F _)
  let B := fun n => den (C (p n))
  let A := fun n => B n + size (C (p n))
  have rate : Modulus A B F :=
    fun k r s a b => (m k _ _ (Nat.le_trans a (ge r)) (Nat.le_trans b (ge s))).shift
  exact sm.square h (fun n => den_pos (C (p n))) (fun _ => Nat.le_add_right _ _) rate wl w

theorem sample_reached (h : Three Q e f i) (sm : Sample Q e f i) : ReachedStep Q e f i := by
  rintro x a b ⟨_,lim⟩ nx inc
  obtain ⟨y,c,m⟩ := sample_square h sm lim nx inc
  exact ⟨y,y,c,m⟩

#print axioms Sample.step
#print axioms sample_square
#print axioms sample_reached
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
