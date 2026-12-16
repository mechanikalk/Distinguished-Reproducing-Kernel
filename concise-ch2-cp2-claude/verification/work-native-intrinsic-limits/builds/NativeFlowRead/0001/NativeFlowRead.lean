import NativeFlowChannel

/-! Recognize quadrance and spread from their diagonal and omitted
labels, then reconstruct both measurements from either one. -/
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

open Projective (metric quadrance spread)
variable {A : X → X → X → Prop}

theorem calibrate (p : ReciprocalPanel Q e f i) (s : Equivalent Q (Contact A))
    (known : ∀ a, Diagonal A a ∨ Missing A a ↔ Origin Q a ∨ a=e) (a : X) :
    UnitMark A a ↔ a=e := by
  refine ⟨fun ⟨k,ne⟩ => ((known _).mp k).elim (fun z => False.elim (ne ((s.origin _).mp z))) id,?_⟩
  rintro rfl
  exact ⟨(known _).mpr (.inr rfl),fun z => p.moves.unit_from_reflection p.reflection ((s.origin _).mpr z)⟩

theorem rebuild (s : Equivalent Q (Contact A)) (unit : ∀ a, UnitMark A a ↔ a=e)
    (x y q t : X) : Rebuild A x y q t ↔ metric Q e true x y q t := by
  constructor
  · rintro ⟨a,k,m⟩
    obtain rfl := (unit a).mp k
    exact (s.metric _ _ _ _ _ _).mpr m
  · exact fun m => ⟨e,(unit _).mpr rfl,(s.metric _ _ _ _ _ _).mp m⟩

variable (p : ReciprocalPanel Q e f i) (clean : ∀ x, ¬ Q x x) (rep : Repeatable Q e)
include p clean

theorem available (x y : X) : ∃ q t, metric Q e true x y q t :=
  (p.defined _ _).mpr ⟨clean x,clean y⟩

theorem edge_value {q t : X} (g : metric Q e true x y q t) :
    (Q x y ↔ q=e) ∧ (Q x y ↔ Origin Q t) := by
  obtain ⟨_,_,d⟩ := available p clean x x
  obtain ⟨_,rfl⟩ := p.diagonal_labels d
  exact ⟨(p.measured_incidence g d).2,(p.measurements.incident x y t ⟨q,g⟩).symm⟩

include rep
theorem read_quadrance (a : Agree A (quadrance Q e true)) :
    Decodes Q e A ∧ IsQuadrance A := by
  obtain ⟨o,ho⟩ := p.reflection.origin
  have full (x y : X) : ∃ q, A x y q := by
    obtain ⟨q,t,g⟩ := available p clean x y
    exact ⟨q,(a _ _ _).mpr ⟨t,g⟩⟩
  have diag (u : X) : Diagonal A u ↔ Origin Q u := by
    constructor
    · rintro ⟨x,k⟩
      obtain ⟨_,g⟩ := (a _ _ _).mp k
      exact (p.diagonal_labels g).1
    · intro z
      obtain ⟨q,t,g⟩ := available p clean o o
      exact ⟨o,p.moves.zero_unique (p.diagonal_labels g).1 z ▸ (a o o q).mpr ⟨t,g⟩⟩
  have info : (∀ u, Missing A u ↔ u=e) ∧ Equivalent Q (Contact A) := by
    apply comparison p full (.inl rfl)
    · intro x y q k
      obtain ⟨_,g⟩ := (a x y q).mp k
      exact (p.normalized ((p.metric_iff _ _ _ _ _).mp g)).1.1
    · intro x y q k
      obtain ⟨_,g⟩ := (a x y q).mp k
      exact (edge_value p clean g).1
    · intro x y q k ne r
      obtain ⟨t,g⟩ := (a x y q).mp k
      obtain ⟨s,m⟩ := rep g ne r
      exact ⟨s,(a r s q).mpr ⟨t,m⟩⟩
  obtain ⟨miss,s⟩ := info
  have unit := calibrate p s (fun u => or_congr (diag u) (miss u))
  have tag : IsQuadrance A := ⟨o,(diag o).mpr ho,(s.origin o).mp ho⟩
  refine ⟨⟨s,unit,?_,?_,rebuild s unit⟩,tag⟩
  · exact fun u => (diag u).trans ⟨fun z => .inl ⟨tag,z⟩,
      fun g => g.elim And.right (fun j => False.elim (j.1 tag))⟩
  · exact fun u => (miss u).trans ⟨fun z => .inl ⟨tag,z⟩,
      fun g => g.elim And.right (fun j => False.elim (j.1 tag))⟩

theorem read_spread (a : Agree A (spread Q e true)) :
    Decodes Q e A ∧ ¬ IsQuadrance A := by
  obtain ⟨o,ho⟩ := p.reflection.origin
  have full (x y : X) : ∃ t, A x y t := by
    obtain ⟨q,t,g⟩ := available p clean x y
    exact ⟨t,(a _ _ _).mpr ⟨q,g⟩⟩
  have diag (u : X) : Diagonal A u ↔ u=e := by
    constructor
    · rintro ⟨x,k⟩
      obtain ⟨_,g⟩ := (a _ _ _).mp k
      exact (p.diagonal_labels g).2
    · rintro rfl
      obtain ⟨q,t,g⟩ := available p clean o o
      exact ⟨o,(p.diagonal_labels g).2 ▸ (a o o t).mpr ⟨q,g⟩⟩
  have info : (∀ u, Missing A u ↔ u=o) ∧ Equivalent Q (Contact A) := by
    apply comparison p full (zero_axis ho)
    · intro x y t k
      obtain ⟨_,g⟩ := (a x y t).mp k
      exact (p.normalized ((p.metric_iff _ _ _ _ _).mp g)).2.1.1
    · intro x y t k
      obtain ⟨_,g⟩ := (a x y t).mp k
      exact (edge_value p clean g).2.trans ⟨fun z => p.moves.zero_unique z ho,fun u => u.symm ▸ ho⟩
    · intro x y t k ne r
      obtain ⟨q,g⟩ := (a x y t).mp k
      obtain ⟨s,m⟩ := rep g ne r
      exact ⟨s,(a r s t).mpr ⟨q,m⟩⟩
  obtain ⟨miss,s⟩ := info
  have zero (u : X) : Missing A u ↔ Origin Q u :=
    (miss u).trans ⟨fun k => k.symm ▸ ho,fun z => p.moves.zero_unique z ho⟩
  have unit := calibrate p s (fun u => (or_congr (diag u) (zero u)).trans or_comm)
  have tag : ¬ IsQuadrance A := by
    rintro ⟨u,d,k⟩
    exact p.moves.unit_from_reflection p.reflection ((diag u).mp d ▸ (s.origin u).mpr k)
  refine ⟨⟨s,unit,?_,?_,rebuild s unit⟩,tag⟩
  · exact fun u => (diag u).trans ⟨fun z => .inr ⟨tag,z⟩,
      fun g => g.elim (fun j => False.elim (tag j.1)) And.right⟩
  · exact fun u => (zero u).trans ⟨fun z => .inr ⟨tag,z⟩,
      fun g => g.elim (fun j => False.elim (tag j.1)) And.right⟩

theorem decode (a : Channel Q e A) :
    Decodes Q e A ∧ (IsQuadrance A ↔ Agree A (quadrance Q e true)) ∧
    (¬ IsQuadrance A ↔ Agree A (spread Q e true)) := by
  have q := fun g : Agree A (quadrance Q e true) => read_quadrance p clean rep g
  have t := fun g : Agree A (spread Q e true) => read_spread p clean rep g
  exact ⟨a.elim (fun g => (q g).1) (fun g => (t g).1),
    ⟨fun d => a.elim id (fun g => False.elim ((t g).2 d)),fun g => (q g).2⟩,
    ⟨fun d => a.elim (fun g => False.elim (d (q g).2)) id,fun g => (t g).2⟩⟩

#print axioms read_quadrance
#print axioms read_spread
#print axioms decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
