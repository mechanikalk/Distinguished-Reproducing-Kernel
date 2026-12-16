import NativeAxisPressure

/-! A return to the origin gives every mark readings at arbitrarily
late stages. This argument uses no pencil hypotheses. In the incidence
definition of a sum all possible origins pass exactly the same tests.
The meaning at a late reading supplies a certificate for the geometry,
which rules out the return. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Plus Numeral)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

theorem redirect_origin (s : Plus Q e f y e o) (ho : Origin Q o) (hz : Origin Q z) :
    Plus Q e f y e z := by
  obtain ⟨_,u,d,g,c,same⟩ := s
  exact ⟨PencilMoves.zero_axis hz,u,d,g,c,fun w rw =>
    ⟨fun hit => False.elim (ho w ((same w rw).mp hit)),fun hit => False.elim (hz w hit)⟩⟩

/-- A returning path gives readings along any sequence of consecutive
addresses. Prepending one address moves the induction to its predecessor. -/
theorem return_reading (my : Mark Q e f y) (s : Plus Q e f y e o) (ho : Origin Q o)
    (F : Nat → Nat) (step : ∀ k, F k.succ=(F k).succ) (m : Mark Q e f x) :
    ∃ k, Numeral Q e f (F k) x := by
  have close (G : Nat → Nat) (next : ∀ k, G k.succ=(G k).succ)
      (base : ∀ z, Origin Q z → ∃ k, Numeral Q e f (G k) z) :
      ∀ a, Mark Q e f a → ∃ k, Numeral Q e f (G k) a := by
    intro a ma
    refine ma (fun t => ∃ k, Numeral Q e f (G k) t) base ?_
    rintro u v ⟨k,hu⟩ inc
    refine ⟨k.succ,?_⟩
    rw [next]
    exact ⟨u,hu,inc⟩
  suffices all : ∀ n, ∀ G : Nat → Nat, G 0=n → (∀ k, G k.succ=(G k).succ) →
      ∀ a, Mark Q e f a → ∃ k, Numeral Q e f (G k) a from all _ F rfl step x m
  refine Nat.rec ?_ ?_
  · intro G init next
    exact close G next (fun z hz => ⟨0,init.symm ▸ (show Numeral Q e f 0 z from hz)⟩)
  · intro n ih G init next
    let H := fun j : Nat => Nat.casesOn (motive := fun _ => Nat) j n G
    have inc : ∀ k, H k.succ=(H k).succ := by
      intro k
      cases k with
      | zero => exact init
      | succ k => exact next k
    obtain ⟨k,draw⟩ := ih H rfl inc y my
    apply close G next
    intro z hz
    refine ⟨k,?_⟩
    change Numeral Q e f (H k.succ) z
    rw [inc]
    exact ⟨y,draw,redirect_origin s ho hz⟩

theorem no_late_alias (x : X) (m : Mark Q e f x)
    (mean : ∀ k, Numeral Q e f (levels Q e f i k).count x →
      PointCheck.meaning Q e f i (levels Q e f i k).count) : NoReturn Q e f := by
  intro y o my inc ho
  obtain ⟨k,draw⟩ :=
    return_reading my inc ho (fun k => (levels Q e f i k).count) (fun _ => rfl) m
  have three := ((PointCheck.certificate_at k).mp (mean k draw)).1.original
  exact no_return (pressure_iff.mpr three) y o my inc ho

theorem no_alias (x : X) (m : Mark Q e f x)
    (mean : ∀ n, Numeral Q e f n x → PointCheck.meaning Q e f i n) :
    NoReturn Q e f :=
  no_late_alias (i:=i) x m (fun _ => mean _)

#print axioms redirect_origin
#print axioms return_reading
#print axioms no_late_alias
#print axioms no_alias
end Concise.NativeIncidenceDiagram.LocalBook.Axis
