import NativePolarPencils

/-! All six grid requirements are invariant under arbitrary relabeling
of incidence. A naming of one radial travels along the same map. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.Relabel
open NativeIncidencePlane (Origin Radial Grid Plus)
open NativeCompletedScalarAlgebra (Scalar)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} (r : Relabel Q R)
include r

private theorem all_points {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (r.send x)) : (∀ x, A x) ↔ (∀ y, B y) := by
  constructor
  · intro a y
    obtain ⟨x,rfl⟩ := r.onto y
    exact (h x).mp (a x)
  · exact fun b x => (h x).mpr (b (r.send x))

private theorem some_point {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (r.send x)) : (∃ x, A x) ↔ (∃ y, B y) := by
  constructor
  · rintro ⟨x,a⟩
    exact ⟨_,(h x).mp a⟩
  · rintro ⟨y,b⟩
    obtain ⟨x,rfl⟩ := r.onto y
    exact ⟨_,(h x).mpr b⟩

theorem pencils (e f : X) : Pencils Q e f ↔ Pencils R (r.send e) (r.send f) := by
  let u := r.send e
  let v := r.send f
  have cover : (∀ x, ∃ a b, Grid Q e f a b x) ↔ (∀ x, ∃ a b, Grid R u v a b x) := by
    apply r.all_points
    intro x
    apply r.some_point
    intro a
    apply r.some_point
    exact fun b => r.grid e f a b x
  have strip : (∀ a o x, Origin Q o → Grid Q e f a o x → x=a) ↔
      (∀ a o x, Origin R o → Grid R u v a o x → x=a) := by
    iterate 3
      apply r.all_points
      intro
    rename_i a o x
    exact imp_congr (r.origin o) (imp_congr (r.grid e f a o x) ⟨congrArg r.send,r.inj⟩)
  have zeroSum : (∀ a b o c, Origin Q o → Plus Q e f a b o → Plus Q e f a b c → Origin Q c) ↔
      (∀ a b o c, Origin R o → Plus R u v a b o → Plus R u v a b c → Origin R c) := by
    iterate 4
      apply r.all_points
      intro
    rename_i a b o c
    exact imp_congr (r.origin o) (imp_congr (r.plus e f a b o)
      (imp_congr (r.plus e f a b c) (r.origin c)))
  have reverse : (∀ x a, Radial Q e a → Q x a → Q a x) ↔
      (∀ x a, Radial R u a → R x a → R a x) := by
    apply r.all_points
    intro x
    apply r.all_points
    exact fun a => imp_congr (r.radial e a) (imp_congr (r.respects x a) (r.respects a x))
  have swap : (∀ a b c d x y p q, Grid Q e f a b x → Grid Q e f c d y →
      Grid Q e f b a p → Grid Q e f d c q →
      (Origin Q a ∨ Origin Q b ∨ Origin Q c ∨ Origin Q d) → Q x y → Q p q) ↔
      (∀ a b c d x y p q, Grid R u v a b x → Grid R u v c d y →
      Grid R u v b a p → Grid R u v d c q →
      (Origin R a ∨ Origin R b ∨ Origin R c ∨ Origin R d) → R x y → R p q) := by
    iterate 8
      apply r.all_points
      intro
    rename_i a b c d x y p q
    exact imp_congr (r.grid e f a b x) (imp_congr (r.grid e f c d y)
      (imp_congr (r.grid e f b a p) (imp_congr (r.grid e f d c q)
        (imp_congr (or_congr (r.origin a) (or_congr (r.origin b) (or_congr (r.origin c)
          (r.origin d)))) (imp_congr (r.respects x y) (r.respects p q))))))
  exact ⟨fun h => ⟨cover.mp h.cover,strip.mp h.strip,zeroSum.mp h.zeroSum,
      reverse.mp h.reverse,swap.mp h.swap,(r.chords e f).mp h.lines⟩,
    fun h => ⟨cover.mpr h.cover,strip.mpr h.strip,zeroSum.mpr h.zeroSum,
      reverse.mpr h.reverse,swap.mpr h.swap,(r.chords e f).mpr h.lines⟩⟩

theorem axisData (e f : X) (s : Scalar → X) :
    AxisData Q e f s ↔ AxisData R (r.send e) (r.send f) (fun a => r.send (s a)) := by
  constructor
  · intro h
    refine ⟨(r.origin _).mp h.zero,congrArg r.send h.one,?_,
      fun a b => (r.plus _ _ _ _ _).mp (h.add a b),
      fun a b => (r.times _ _ _ _ _).mp (h.mul a b),
      fun a => (r.conjugate _ _ _ _).mp (h.star a)⟩
    intro y hy
    obtain ⟨x,rfl⟩ := r.onto y
    obtain ⟨a,ha⟩ := h.spans _ ((r.radial _ _).mpr hy)
    exact ⟨a,congrArg r.send ha⟩
  · intro h
    refine ⟨(r.origin _).mpr h.zero,r.inj h.one,?_,
      fun a b => (r.plus _ _ _ _ _).mpr (h.add a b),
      fun a b => (r.times _ _ _ _ _).mpr (h.mul a b),
      fun a => (r.conjugate _ _ _ _).mpr (h.star a)⟩
    intro x hx
    obtain ⟨a,ha⟩ := h.spans _ ((r.radial _ _).mp hx)
    exact ⟨a,r.inj ha⟩

theorem axisData_map (e f : X) (s : Scalar → X) (t : Scalar → Y)
    (hs : ∀ a, r.send (s a)=t a) : AxisData Q e f s ↔ AxisData R (r.send e) (r.send f) t := by
  rw [← show (fun a => r.send (s a))=t from funext hs]
  exact r.axisData e f s

#print axioms all_points
#print axioms some_point
#print axioms pencils
#print axioms axisData
#print axioms axisData_map
end Concise.NativeIncidenceDiagram.Relabel
