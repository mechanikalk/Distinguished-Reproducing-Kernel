import NativeFlowBase

/-! Compare a stream of finite drawings with a point without choosing
an infinite sequence of representatives on the original carrier.
The statement of convergence quantifies over each representative. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable {C D E : Nat → GaussianCode} {U : Nat → X}

def Tends (Q : X → X → Prop) (e f i : X) (C : Nat → GaussianCode) (x : X) :=
  ∀ c : GaussianCode, PointPositive Q e f c → ∃ N, ∀ n, N ≤ n →
    ∀ u, PointEncoded Q e f i (C n) u → u=x ∨ PointWithin Q e f i u x c

def Arrive (Q : X → X → Prop) (e f i : X) (C : Nat → GaussianCode) (x : X) :=
  RapidCode Q e f C ∧ Tends Q e f i C x

def Through (Q : X → X → Prop) (e f i : X) (T : X → X → X → Prop) :=
  ∀ {C D E x y z}, Arrive Q e f i C x → Arrive Q e f i D y → Arrive Q e f i E z →
    (∀ n, ∃ a b c, PointEncoded Q e f i (C n) a ∧ PointEncoded Q e f i (D n) b ∧
      PointEncoded Q e f i (E n) c ∧ T a b c) → T x y z

structure Continuity (Q : X → X → Prop) (e f i : X) : Prop where
  finish : ∀ {C}, RapidCode Q e f C → ∃ x, Tends Q e f i C x
  plus : Through Q e f i (Plus Q e f)
  times : Through Q e f i (Times Q e f)
  star : ∀ {C D x y}, Arrive Q e f i C x → Arrive Q e f i D y →
    (∀ n, ∃ a b, PointEncoded Q e f i (C n) a ∧ PointEncoded Q e f i (D n) b ∧
      Conjugate Q e f a b) → Conjugate Q e f x y

theorem Arrive.later (hc : Arrive Q e f i C x) (g : Nat → Nat) (ge : ∀ n, n ≤ g n) :
    Arrive Q e f i (fun n => C (g n)) x := by
  refine ⟨fun n r s a b => hc.1 n _ _ (Nat.le_trans a (ge r)) (Nat.le_trans b (ge s)),?_⟩
  intro c h
  obtain ⟨N,near⟩ := hc.2 c h
  exact ⟨N,fun n a => near (g n) (Nat.le_trans a (ge n))⟩

variable (h : Three Q e f i)
include h

theorem speed_iff : RapidCode Q e f C ↔ Fast Q e f C :=
  ⟨fun p n r s a b => p n r s ((nat_le_external h _ _).mp a) ((nat_le_external h _ _).mp b),
    fun p n r s a b => p n r s ((nat_le_external h _ _).mpr a) ((nat_le_external h _ _).mpr b)⟩

theorem tends_iff (u : Realizes Q e f i C U) :
    Tends Q e f i C x ↔ PointTends Q e f i U x := by
  constructor
  · intro g c pos
    obtain ⟨N,a⟩ := g c pos
    exact ⟨N,fun n late => a n ((nat_le_external h _ _).mp late) _ (u n)⟩
  · intro g c pos
    obtain ⟨N,a⟩ := g c pos
    exact ⟨N,fun n late _ v => (h.code_unique (u n) v) ▸ a n ((nat_le_external h _ _).mpr late)⟩

theorem arrive_rapid (a : Arrive Q e f i C x) (u : Realizes Q e f i C U) :
    PointRapidTo Q e f i U x :=
  ⟨⟨C,u,(speed_iff h).mp a.1⟩,(tends_iff h u).mp a.2⟩

theorem to_arrive (a : PointRapidTo Q e f i U x) :
    ∃ C, Realizes Q e f i C U ∧ Arrive Q e f i C x := by
  obtain ⟨⟨C,u,r⟩,t⟩ := a
  exact ⟨C,u,(speed_iff h).mpr r,(tends_iff h u).mpr t⟩

theorem through_uniform (uni : Uniform Q e f i) {T : X → X → X → Prop}
    (act : PointGraph Q e f i T) : Through Q e f i T := by
  intro C D E x y z xc yd ze each
  obtain ⟨_,u⟩ := uniform_streams h uni C
  obtain ⟨_,v⟩ := uniform_streams h uni D
  obtain ⟨_,w⟩ := uniform_streams h uni E
  apply act (arrive_rapid h xc u) (arrive_rapid h yd v) (arrive_rapid h ze w)
  intro n
  obtain ⟨_,_,_,a,b,c,t⟩ := each n
  exact h.code_unique a (u n) ▸ h.code_unique b (v n) ▸ h.code_unique c (w n) ▸ t

theorem uniform_continuity (uni : Uniform Q e f i) : Continuity Q e f i := by
  have l := h.point.limits
  refine ⟨?_,through_uniform h uni l.plus,through_uniform h uni l.times,?_⟩
  · intro C fast
    obtain ⟨_,u⟩ := uniform_streams h uni C
    obtain ⟨_,t⟩ := l.finish ⟨C,u,(speed_iff h).mp fast⟩
    exact ⟨_,(tends_iff h u).mpr t⟩
  · intro C D x y cx dy each
    obtain ⟨_,u⟩ := uniform_streams h uni C
    obtain ⟨_,v⟩ := uniform_streams h uni D
    apply l.conjugate (arrive_rapid h cx u) (arrive_rapid h dy v)
    intro n
    obtain ⟨_,_,a,b,t⟩ := each n
    exact h.code_unique a (u n) ▸ h.code_unique b (v n) ▸ t

#print axioms Arrive.later
#print axioms uniform_continuity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
