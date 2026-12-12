import NativeOperationTransport
import NativePointState

/-! Transport of the signed area construction and its readout by an
incidence bijection. No choice of a chart or of a preimage function
enters the argument. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.Relabel

private theorem map_iff {a b c d : Prop} (h : a ↔ c) (k : b ↔ d) :
    (a ↔ b) ↔ (c ↔ d) :=
  ⟨fun i => h.symm.trans (i.trans k),fun i => h.trans (i.trans k.symm)⟩

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} (r : Relabel Q R)
include r

private theorem map_exists {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (r.send x)) : (∃ x, A x) ↔ (∃ y, B y) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨r.send x,(h x).mp hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := r.onto y
    exact ⟨x,(h x).mpr hy⟩

private theorem map_all {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (r.send x)) : (∀ x, A x) ↔ (∀ y, B y) := by
  constructor
  · intro a y
    obtain ⟨x,rfl⟩ := r.onto y
    exact (h x).mp (a x)
  · exact fun b x => (h x).mpr (b (r.send x))

theorem scale (e f a x y : X) :
    Scale Q e f a x y ↔ Scale R (r.send e) (r.send f) (r.send a) (r.send x) (r.send y) := by
  refine and_congr (r.radial e a) ?_
  iterate 4
    apply r.map_exists
    intro
  rename_i p q u v
  exact and_congr (r.grid e f p q x) (and_congr (r.times e f a p u)
    (and_congr (r.times e f a q v) (r.grid e f u v y)))

theorem area (e f x y z : X) :
    Area Q e f x y z ↔ Area R (r.send e) (r.send f) (r.send x) (r.send y) (r.send z) := by
  iterate 6
    apply r.map_exists
    intro
  rename_i a b c d u v
  exact and_congr (r.grid e f a b x) (and_congr (r.grid e f c d y)
    (and_congr (r.times e f a d u) (and_congr (r.times e f b c v) (r.difference e f u v z))))

theorem shift (e f x y z : X) :
    Shift Q e f x y z ↔ Shift R (r.send e) (r.send f) (r.send x) (r.send y) (r.send z) := by
  apply r.map_exists
  exact fun a => and_congr (r.pairing e f x y a) (r.plus e f e a z)

theorem stretch (e f x y w z : X) :
    Stretch Q e f x y w z ↔
      Stretch R (r.send e) (r.send f) (r.send x) (r.send y) (r.send w) (r.send z) := by
  apply r.map_exists
  intro k
  refine and_congr (r.pairing e f w y k) ?_
  apply r.map_exists
  intro v
  refine and_congr (r.scale e f k x v) ?_
  apply r.map_exists
  intro u
  refine and_congr (r.addition e f w v u) ?_
  apply r.map_exists
  exact fun a => and_congr (r.shift e f x y a) (r.scale e f a u z)

theorem volume (e f x y z : X) :
    Volume Q e f x y z ↔ Volume R (r.send e) (r.send f) (r.send x) (r.send y) (r.send z) := by
  apply r.map_exists
  intro p
  refine and_congr (r.stretch e f x y e p) ?_
  apply r.map_exists
  exact fun q => and_congr (r.stretch e f x y f q) (r.area e f p q z)

theorem signedVolume (e f : X) (sign : Bool) (x y z : X) :
    SignedVolume Q e f sign x y z ↔
      SignedVolume R (r.send e) (r.send f) sign (r.send x) (r.send y) (r.send z) := by
  cases sign with
  | true => exact r.volume e f x y z
  | false =>
    apply r.map_exists
    intro o
    refine and_congr (r.origin o) ?_
    apply r.map_exists
    intro w
    refine and_congr (r.addition e f x w o) ?_
    apply r.map_exists
    exact fun d => and_congr (r.volume e f w y d) (r.reciprocal e f d z)

variable {k : X → X → X} {l : Y → Y → Y}

theorem readout (e f : X) (sign : Bool)
    (hk : ∀ x y, r.send (k x y)=l (r.send x) (r.send y)) :
    Readout Q e f sign k ↔ Readout R (r.send e) (r.send f) sign l := by
  refine and_congr ?_ (imp_congr Iff.rfl ?_)
  · iterate 3
      apply r.map_all
      intro
    rename_i x y z
    exact map_iff (r.signedVolume e f sign x y z)
      ⟨fun p => (congrArg r.send p).trans (hk x y),fun p => r.inj (p.trans (hk x y).symm)⟩
  · apply r.map_all
    intro x
    apply r.map_all
    intro y
    rw [← hk x y]
    exact map_iff (r.origin (k x y)) (r.respects x y)

theorem step {I : Type} (sign : Bool)
    {s t : PointState X I} {a b : PointState Y I}
    (he : r.send s.e=a.e) (hf : r.send s.f=a.f)
    (hs : ∀ i x, r.send (s.cell i x)=a.cell i (r.send x))
    (hk : ∀ x y, r.send (k x y)=l (r.send x) (r.send y))
    (hu : r.send t.e=b.e) (hv : r.send t.f=b.f)
    (ht : ∀ i x, r.send (t.cell i x)=b.cell i (r.send x)) :
    Step Q sign s k t ↔ Step R sign a l b := by
  unfold Step
  rw [← he,← hf,← hu,← hv]
  refine and_congr (r.frame s.e s.f) (and_congr ?_ (and_congr
    (r.turn s.e s.f s.e t.e) (and_congr (r.turn s.e s.f s.f t.f) ?_)))
  · apply r.map_all
    intro x
    apply r.map_all
    intro y
    rw [← hk x y]
    exact r.signedVolume s.e s.f sign x y (k x y)
  · apply forall_congr'
    intro i
    apply r.map_all
    intro x
    apply r.map_all
    intro y
    rw [← hs i x,← ht i y]
    exact imp_congr (r.turn s.e s.f x y) (r.turn s.e s.f (s.cell i x) (t.cell i y))

theorem rotation (e f : X) {g : Relabel Q Q} {j : Relabel R R}
    (hg : ∀ x, r.send (g.send x)=j.send (r.send x)) :
    Rotation Q e f g ↔ Rotation R (r.send e) (r.send f) j := by
  refine and_congr (r.presents hg e f) (and_congr ?_ ?_)
  · apply r.map_all
    intro x
    rw [← hg,← hg,← hg,← hg]
    exact ⟨congrArg r.send,r.inj⟩
  · rw [← hg,← hg]
    exact not_congr ⟨congrArg r.send,r.inj⟩

#print axioms map_iff
#print axioms map_exists
#print axioms map_all
#print axioms scale
#print axioms area
#print axioms shift
#print axioms stretch
#print axioms volume
#print axioms signedVolume
#print axioms readout
#print axioms step
#print axioms rotation
end Concise.NativeIncidenceDiagram.Relabel
