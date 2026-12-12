import NativePlaneLanguage
import NativeDiagramTransport

/-! The oriented construction of a turn in the incidence language is
invariant under any relabeling. No assumption of a coordinate chart,
distinguished axes or dimension enters this transport. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.Relabel
open NativeIncidencePlane (Origin Same Corner Grid Plus Opposite)

private theorem transport_iff {a b c d : Prop} (h : a ↔ c) (k : b ↔ d) :
    (a ↔ b) ↔ (c ↔ d) :=
  ⟨fun i => h.symm.trans (i.trans k),fun i => h.trans (i.trans k.symm)⟩

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} (r : Relabel Q R)
include r

private theorem transport_all {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (r.send x)) : (∀ x, A x) ↔ (∀ y, B y) := by
  constructor
  · intro a y
    obtain ⟨x,rfl⟩ := r.onto y
    exact (h x).mp (a x)
  · exact fun b x => (h x).mpr (b (r.send x))

private theorem transport_some {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (r.send x)) : (∃ x, A x) ↔ (∃ y, B y) := by
  constructor
  · rintro ⟨x,a⟩
    exact ⟨_,(h x).mp a⟩
  · rintro ⟨y,b⟩
    obtain ⟨x,rfl⟩ := r.onto y
    exact ⟨_,(h x).mpr b⟩

theorem plane : Plane Q ↔ Plane R :=
  and_congr r.fork (not_congr r.box)

theorem normal (d k : X) : Normal Q d k ↔ Normal R (r.send d) (r.send k) := by
  apply r.transport_all
  exact fun z => imp_congr (r.radial d z) (not_congr (r.respects z k))

theorem parallel (d x y : X) :
    Parallel Q d x y ↔ Parallel R (r.send d) (r.send x) (r.send y) := by
  apply r.transport_all
  exact fun k => imp_congr (r.normal d k) (transport_iff (r.respects x k) (r.respects y k))

theorem reflect (x y : X) : Reflect Q x y ↔ Reflect R (r.send x) (r.send y) := by
  refine and_congr (r.radial x y) ?_
  apply r.transport_some
  intro z
  apply r.transport_some
  intro w
  exact and_congr (not_congr (r.radial x z)) (and_congr (r.parallel z x w)
    (and_congr (r.parallel x z w) (r.parallel w y z)))

theorem unitPoint (x : X) : UnitPoint Q x ↔ UnitPoint R (r.send x) := by
  apply r.transport_some
  exact fun y => and_congr (r.reflect x y) (r.respects x y)

theorem frame (e f : X) : Frame Q e f ↔ Frame R (r.send e) (r.send f) :=
  and_congr (r.unitPoint e) (and_congr (r.unitPoint f) (r.normal e f))

theorem origin (x : X) : Origin Q x ↔ Origin R (r.send x) := by
  apply r.transport_all
  exact fun y => not_congr (r.respects x y)

theorem same (e x y : X) : Same Q e x y ↔ Same R (r.send e) (r.send x) (r.send y) := by
  apply r.transport_all
  exact fun w => imp_congr (r.radial e w) (transport_iff (r.respects x w) (r.respects y w))

theorem corner (e f d : X) : Corner Q e f d ↔ Corner R (r.send e) (r.send f) (r.send d) :=
  and_congr (r.same e e d) (r.same f f d)

theorem grid (e f a b z : X) :
    Grid Q e f a b z ↔ Grid R (r.send e) (r.send f) (r.send a) (r.send b) (r.send z) := by
  refine and_congr (r.radial e a) (and_congr (r.radial e b) (and_congr (r.same e a z) ?_))
  apply r.transport_some
  intro d
  apply r.transport_some
  intro w
  exact and_congr (r.corner e f d) (and_congr (r.radial d w)
    (and_congr (r.same e b w) (r.same f z w)))

theorem plus (e f a b c : X) :
    Plus Q e f a b c ↔ Plus R (r.send e) (r.send f) (r.send a) (r.send b) (r.send c) := by
  refine and_congr (r.radial e c) ?_
  apply r.transport_some
  intro z
  apply r.transport_some
  intro d
  exact and_congr (r.grid e f a b z) (and_congr (r.corner e f d) (r.same d z c))

theorem opposite (e f a b : X) :
    Opposite Q e f a b ↔ Opposite R (r.send e) (r.send f) (r.send a) (r.send b) := by
  apply r.transport_some
  exact fun o => and_congr (r.origin o) (r.plus e f a b o)

theorem turn (e f x y : X) :
    Turn Q e f x y ↔ Turn R (r.send e) (r.send f) (r.send x) (r.send y) := by
  apply r.transport_some
  intro a
  apply r.transport_some
  intro b
  apply r.transport_some
  intro c
  exact and_congr (r.grid e f a b x) (and_congr (r.opposite e f a c) (r.grid e f b c y))

theorem presents {g : X → X} {k : Y → Y} (h : ∀ x, r.send (g x)=k (r.send x)) (e f : X) :
    Presents Q e f g ↔ Presents R (r.send e) (r.send f) k := by
  refine and_congr (r.frame e f) ?_
  apply r.transport_all
  intro x
  apply r.transport_all
  intro y
  exact transport_iff (r.turn e f x y) ⟨fun p => (congrArg r.send p).trans (h x),
    fun p => r.inj (p.trans (h x).symm)⟩

#print axioms transport_iff
#print axioms transport_all
#print axioms transport_some
#print axioms plane
#print axioms normal
#print axioms parallel
#print axioms reflect
#print axioms unitPoint
#print axioms frame
#print axioms origin
#print axioms same
#print axioms corner
#print axioms grid
#print axioms plus
#print axioms opposite
#print axioms turn
#print axioms presents
end Concise.NativeIncidenceDiagram.Relabel
