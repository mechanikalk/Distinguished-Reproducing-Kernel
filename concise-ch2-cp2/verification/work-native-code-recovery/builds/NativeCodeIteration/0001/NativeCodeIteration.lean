import NativeCodeBootstrap

/-! Alternate either decoding any finite number of times. The cubic
return needs no metric premise. A measurement step is legal precisely
when the original compact table includes its diagonal. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

variable {P : X → X → Prop}

def Again (Q : X → X → Prop) (e f : X) : List Bool → X → X → Prop
  | [] => Q
  | true :: steps => KernelEdges (Compact (Again Q e f steps) e f)
  | false :: steps => MeasuredEdges (Readings (Again Q e f steps) e f)

def Available (Q : X → X → Prop) (e f : X) (steps : List Bool) :=
  false ∈ steps → AllDiagonals (Readings Q e f)

theorem repeat_read (h : Three Q e f i) (steps : List Bool)
    (ok : Available Q e f steps) : Readback Q (Again Q e f steps) e f := by
  induction steps with
  | nil => exact readback _ _ (fun _ _ => Iff.rfl)
  | cons s rest ih =>
    have g := ih (fun mem => ok (.tail _ mem))
    have h' := (g.restore h).inputs
    apply readback
    intro x y
    apply (g.incidence x y).trans
    cases s with
    | true => exact kernel_edges h' x y
    | false =>
      have d : AllDiagonals (Readings (Again Q e f rest) e f) := by
        intro z
        obtain ⟨q,t,m⟩ := ok (.head _) z
        exact ⟨_,_,(g.metric true z z q t).mp m⟩
      exact (measurement_return h').mpr d x y

theorem repeat_recovery (h : Three Q e f i) (steps : List Bool)
    (ok : Available Q e f steps) :
    Readback Q (Again Q e f steps) e f ∧ Recovered (Again Q e f steps) e f i :=
  let g := repeat_read h steps ok
  ⟨g,g.restore h⟩

theorem all_returns (h : Three Q e f i) :
    (∀ steps, Readback Q (Again Q e f steps) e f ∧ Recovered (Again Q e f steps) e f i) ↔
      ¬ Obstruction Q e f i := by
  have diag := (diagonal_iff h).trans (clean_iff h)
  exact ⟨fun all => diag.mp ((measure_readback h).mp (all [false]).1),
    fun free steps => repeat_recovery h steps (fun _ => diag.mpr free)⟩

theorem kernel_steps (h : Three Q e f i) (n : Nat) :
    let P := Again Q e f (List.replicate n true)
    Readback Q P e f ∧ Recovered P e f i := by
  apply repeat_recovery h
  intro mem
  have never (k : Nat) : false ∉ List.replicate k true := by
    induction k with
    | zero => exact fun g => nomatch g
    | succ k ih =>
      intro g
      cases g with
      | tail _ g => exact ih g
  exact False.elim (never n mem)

#print axioms all_returns
#print axioms kernel_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile
