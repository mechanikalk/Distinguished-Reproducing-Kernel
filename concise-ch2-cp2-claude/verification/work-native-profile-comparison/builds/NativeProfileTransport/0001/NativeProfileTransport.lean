import NativeProfileSeparate

/-! Transport individual drawings and their norm witnesses, without
choosing an inverse relabeling or a sequence of representatives. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

theorem map_exists (g : Relabel Q R) {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (g.send x)) : (∃ x, A x) ↔ ∃ y, B y := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(h x).mp hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := g.onto y
    exact ⟨x,(h x).mpr hy⟩

theorem norm_map (g : Relabel Q R) (e f x y : X) :
    NormGraph Q e f x y ↔ NormGraph R (g.send e) (g.send f) (g.send x) (g.send y) :=
  map_exists g (fun u => and_congr (g.conjugate e f x u) (g.times e f u x y))

theorem window_map (g : Relabel Q R) (e f i x : X) (t s : GaussianTerm) :
    Window Q e f i x t s ↔
      Window R (g.send e) (g.send f) (g.send i) (g.send x) t s := by
  apply map_exists g
  intro r
  apply and_congr (term_map g e f i t r)
  apply or_congr ⟨congrArg g.send,g.inj⟩
  iterate 5
    apply map_exists g
    intro
  rename_i d A w B z
  exact and_congr (g.difference e f r x d) (and_congr (norm_map g e f d A)
    (and_congr (norm_map g e f w B) (and_congr (g.plus e f A B z) (term_map g e f i s z))))

theorem tests_map (g : Relabel Q R) (e f i x : X) :
    SameTests Q e f i x R (g.send e) (g.send f) (g.send i) (g.send x) :=
  ⟨g.origin x,window_map g e f i x,fun t s =>
    map_exists g (fun y => and_congr (g.radial e y)
      (and_congr (g.respects x y) (window_map g e f i y t s)))⟩

def Marked (g : Relabel Q R) (e f i : X) (a b c : Y) :=
  g.send e=a ∧ g.send f=b ∧ g.send i=c

theorem Marked.tests {g : Relabel Q R} (marks : Marked g e f i a b c) (x : X) :
    SameTests Q e f i x R a b c (g.send x) := by
  obtain ⟨rfl,rfl,rfl⟩ := marks
  exact tests_map g e f i x

theorem Marked.axis {g : Relabel Q R} (marks : Marked g e f i a b c)
    (rx : Radial Q e x) : Radial R a (g.send x) :=
  marks.1 ▸ (g.radial e x).mp rx

theorem unique_axis (h : Three R a b c) {g d : Relabel Q R}
    (mg : Marked g e f i a b c) (md : Marked d e f i a b c)
    (rx : Radial Q e x) : g.send x=d.send x :=
  (axis_tests h (mg.axis rx) (md.axis rx)).mp ((mg.tests x).symm.trans (md.tests x))

#print axioms window_map
#print axioms tests_map
#print axioms unique_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile
