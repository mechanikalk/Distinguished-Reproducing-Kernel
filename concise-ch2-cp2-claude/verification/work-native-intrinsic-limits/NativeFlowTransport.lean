import NativeFlowClosed

/-! Pointwise agreement of incidence preserves every witness in a printed
stream, every tolerance test, and each clause of closure under limits. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
variable {X : Type} {Q P : X → X → Prop} {U : X → X → Prop} {e i : X}
variable (s : Equivalent Q P)
include s

theorem shift_transfer (e x y z : X) : Seed.Shift Q e x y z ↔ Seed.Shift P e x y z :=
  exists_congr fun k => and_congr (and_congr (s.radial e y) (and_congr (s.radial e k)
    (or_congr (and_congr (s.origin y) (s.origin k)) (s y k)))) (s.plus e x k z)

theorem expr_transfer (e i : X) (t : Expr) (x : X) : t.Value Q e i x ↔ t.Value P e i x := by
  induction t generalizing x with
  | zero => exact s.origin x
  | unit => exact Iff.rfl
  | imag => exact Iff.rfl
  | shift a b ha hb =>
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (ha u) (and_congr (hb v) (shift_transfer s e u v x))

private theorem carry_print (pr : Printed Q e i U) : Printed P e i U := by
  obtain ⟨Y,z,next,read,h⟩ := pr
  refine ⟨Y,z,next,read,fun j x => (h j x).trans ?_⟩
  exact exists_congr fun y => and_congr (s.recursion (fun _ _ _ => Iff.rfl) e z j y)
    (expr_transfer s e i (read y) x)

theorem printed_transfer (e i : X) (U : X → X → Prop) :
    Printed Q e i U ↔ Printed P e i U := ⟨carry_print s,carry_print s.reverse⟩

theorem later_transfer (e j r : X) : Later Q e j r ↔ Later P e j r :=
  exists_congr fun k => and_congr (s.mark e k) (s.plus e j k r)

theorem positive_transfer (e r : X) : Positive Q e r ↔ Positive P e r :=
  exists_congr fun d => exists_congr fun a =>
    and_congr (and_congr (s.mark e d) (not_congr (s.origin d)))
      (and_congr (and_congr (s.mark e a) (not_congr (s.origin a))) (s.times e d r a))

theorem norm_transfer (e x a : X) : SquareNorm Q e x a ↔ SquareNorm P e x a :=
  exists_congr fun t => and_congr (s.star e x t) (s.times e t x a)

theorem ball_transfer (e x y r : X) : Ball Q e x y r ↔ Ball P e x y r :=
  or_congr Iff.rfl (exists_congr fun d => exists_congr fun a => exists_congr fun w =>
    exists_congr fun b => and_congr (s.minus e x y d) (and_congr (norm_transfer s e d a)
      (and_congr (norm_transfer s e w b) (s.plus e a b r))))

theorem near_transfer (e x y j : X) : Near Q e x y j ↔ Near P e x y j :=
  exists_congr fun d => exists_congr fun a => exists_congr fun b => exists_congr fun r =>
    and_congr (s.minus e x y d) (and_congr (norm_transfer s e d a)
      (and_congr (s.times e a j b) (and_congr (positive_transfer s e r) (s.plus e b r e))))

private theorem carry_fast (g : FastGraph Q e U) : FastGraph P e U := by
  intro j r t mj mr mt jr jt x y u v k step
  exact (near_transfer s e x y k).mp
    (g j r t ((s.mark e j).mpr mj) ((s.mark e r).mpr mr) ((s.mark e t).mpr mt)
      ((later_transfer s e j r).mpr jr) ((later_transfer s e j t).mpr jt) x y u v k
      ((s.plus e j e k).mpr step))

theorem fast_transfer (e : X) (U : X → X → Prop) :
    FastGraph Q e U ↔ FastGraph P e U := ⟨carry_fast s,carry_fast s.reverse⟩

theorem end_transfer (e : X) (U : X → X → Prop) (x : X) : End Q e U x ↔ End P e U x :=
  forall_congr' fun t => imp_congr (positive_transfer s e t)
    (exists_congr fun j => and_congr (s.mark e j) (forall_congr' fun r =>
      imp_congr (s.mark e r) (imp_congr (later_transfer s e j r)
        (forall_congr' fun u => imp_congr Iff.rfl (ball_transfer s e u x t)))))

theorem at_transfer (e i : X) (U : X → X → Prop) (x : X) :
    At Q e i U x ↔ At P e i U x :=
  and_congr (printed_transfer s e i U) (and_congr (fast_transfer s e U) (end_transfer s e U x))

private theorem carry_through {T S : X → X → X → Prop}
    (eq : ∀ x y z, T x y z ↔ S x y z) (act : GraphThrough Q e i T) :
    GraphThrough P e i S := by
  intro U V W x y z a b c each
  apply (eq _ _ _).mp
  apply act ((at_transfer s e i U x).mpr a) ((at_transfer s e i V y).mpr b)
    ((at_transfer s e i W z).mpr c)
  intro j mj
  obtain ⟨_,_,_,dx,dy,dz,t⟩ := each j ((s.mark e j).mp mj)
  exact ⟨_,_,_,dx,dy,dz,(eq _ _ _).mpr t⟩

private theorem carry_graph (g : GraphClosed Q e i) : GraphClosed P e i := by
  refine ⟨?_,carry_through s (s.plus e) g.plus,carry_through s (s.times e) g.times,?_⟩
  · intro U pr fast
    obtain ⟨x,lim⟩ := g.finish ((printed_transfer s e i U).mpr pr) ((fast_transfer s e U).mpr fast)
    exact ⟨x,(end_transfer s e U x).mp lim⟩
  · intro U V x y a b each
    apply (s.star e x y).mp
    apply g.star ((at_transfer s e i U x).mpr a) ((at_transfer s e i V y).mpr b)
    intro j mj
    obtain ⟨_,_,dx,dy,c⟩ := each j ((s.mark e j).mp mj)
    exact ⟨_,_,dx,dy,(s.star e _ _).mpr c⟩

theorem graph_transfer (e i : X) : GraphClosed Q e i ↔ GraphClosed P e i :=
  ⟨carry_graph s,carry_graph s.reverse⟩

#print axioms expr_transfer
#print axioms printed_transfer
#print axioms at_transfer
#print axioms graph_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
