import NativeSeedTransfer

/-! The limit test on comparisons. A constant unit and each constant
origin may be used as parameters. The reverse direction recovers this
test for every incidence change fixing the unit, including ones that
move the second mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


def Arrival (Q : X → X → Prop) (e f i : X) (U : Nat → X) (x : X) :=
  PointRapidTo Q e f i U x ∨ ((Origin Q x ∨ x=e) ∧ ∀ n, U n=x)

structure Limits (Q : X → X → Prop) (e f i : X) : Prop where
  finish : ∀ {U}, PointRapid Q e f i U → ∃ x, PointTends Q e f i U x
  cover : ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    PointReached Q e f i x ∨ PointReached Q e f i y
  closed : KeepSlices Q e f (Arrival Q e f i)

theorem Limits.tests (l : Limits Q e f i) (p : ReciprocalPanel Q e f i) :
    PointTests Q e f i := by
  obtain ⟨o,ho⟩ := p.reflection.origin
  have unit : Arrival Q e f i (fun _ => e) e := .inr ⟨.inr rfl,fun _ => rfl⟩
  have zero : Arrival Q e f i (fun _ => o) o := .inr ⟨.inl ho,fun _ => rfl⟩
  exact ⟨l.finish,fun a b c => p.keep_plus l.closed unit (.inl a) (.inl b) (.inl c),
    fun a b c => p.keep_times l.closed ho zero (.inl a) (.inl b) (.inl c),
    fun a b => p.keep_star l.closed ho zero unit (.inl a) (.inl b),l.cover⟩

variable (h : Three Q e f i)
include h

theorem arrival_iff {U : Nat → X} : Arrival Q e f i U x ↔ PointRapidTo Q e f i U x := by
  refine ⟨?_,Or.inl⟩
  rintro (g|⟨hx,eq⟩)
  · exact g
  have r : PointRapid Q e f i (fun _ => x) :=
    hx.elim (fun ho => zero_rapid h ho) (fun u => u.symm ▸ (rapid_unit h).1)
  obtain ⟨d,read,fast⟩ := r
  exact ⟨⟨d,fun n => by rw [eq n]; exact read n,fast⟩,fun _ _ => ⟨0,fun n _ => .inl (eq n)⟩⟩

theorem arrival_axis {U : Nat → X} (g : PointRapidTo Q e f i U x) :
    Radial Q e x ∧ ∀ n, Radial Q e (U n) := by
  have axis (n : Nat) : Radial Q e (U n) := by
    obtain ⟨_,read,_⟩ := g.1
    obtain ⟨_,_,d⟩ := read n
    exact term_axis h d
  obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
  have zr : PointRapidTo Q e f i (fun _ => o) o := (arrival_iff h).mp
    (.inr ⟨.inl ho,fun _ => rfl⟩)
  exact ⟨(h.point.limits.plus g zr g (fun n => h.ground.2.moves.plus_zero (axis n) ho)).1,axis⟩

theorem keep_probes : KeepSlices Q e f (Arrival Q e f i) := by
  intro g ge A B C T D Z a b c t d z ha hb hc ht hd hz next
  have panel := panel_of_three h
  have read (n : Nat) := panel.slice.mp (next n)
  have l := h.point.limits
  have mv := (arrival_iff h).mp hc
  have tv := (arrival_iff h).mp ht
  have axis := arrival_axis h mv
  refine panel.slice.mpr ⟨?_,l.times ((arrival_iff h).mp hb) tv ((arrival_iff h).mp hd)
      (fun n => (read n).2.1),l.plus ((arrival_iff h).mp ha)
      ((arrival_iff h).mp hd) ((arrival_iff h).mp hz) (fun n => (read n).2.2)⟩
  rcases axis_dichotomy h ge with ⟨_,fix⟩|⟨_,star⟩
  · rw [fix c axis.1]
    exact l.conjugate mv tv (fun n => fix _ (axis.2 n) ▸ (read n).1)
  · obtain ⟨_,p,r,pr,_⟩ := h.ground
    have eq (n : Nat) : T n=C n := r.functional p.grid r.origin p.make (read n).1
      (p.conj_involutive r pr h.no_box (star _ (axis.2 n)))
    obtain ⟨o,ho⟩ := r.origin
    have zr : PointRapidTo Q e f i (fun _ => o) o := (arrival_iff h).mp
      (.inr ⟨.inl ho,fun _ => rfl⟩)
    have plus := l.plus mv zr tv (fun n => (eq n).symm ▸ p.plus_zero (axis.2 n) ho)
    exact p.single ho (p.plus_zero axis.1 ho) plus ▸ p.conj_involutive r pr h.no_box (star c axis.1)

theorem limits : Limits Q e f i :=
  ⟨h.point.limits.finish,h.point.limits.hit,keep_probes h⟩

omit h in
theorem joint_iff : Three Q e f i ↔ ReciprocalPanel Q e f i ∧ Limits Q e f i := by
  refine ⟨fun g => ⟨panel_of_three g,limits g⟩,?_⟩
  rintro ⟨p,l⟩
  exact pressure_iff.mp ⟨fun _ => p.moves.grid,fun _ => ⟨p.no_box,l.tests p⟩,
    fun _ => ⟨p.moves,p.reflection,p.projection⟩⟩

#print axioms Limits.tests
#print axioms keep_probes
#print axioms joint_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
