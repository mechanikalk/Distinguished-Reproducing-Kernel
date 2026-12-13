import NativeProjectiveBalanceExpression

/-! The uncubed table keeps both readings and all paired actions
even after restricting it to the two distinguished labels. Expanding
that restriction returns the original compact datum. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Generation
variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable (d : Datum K e f o)
include d

theorem first_extract_actions (M N : X → X → Prop) :
    let J := Projective.form (KernelEdges K) e true
    Action (Extract J) o M N ↔ Action J o M N := by
  let J := Projective.form (KernelEdges K) e true
  have g := extract_edges J
  have h := first_edges d.spine d.anchor
  have l : Equivalent (KernelEdges K) (KernelEdges (Extract J)) :=
    fun x y => (h x y).trans (g x y)
  exact ⟨fun j => (first_actions d M N).mp (lift_action d l j),
    fun j => ⟨parallel_under g j.rows,parallel_under g j.cols,j.left,j.right,
      fun mx ny z => and_congr (j.labels mx ny z) Iff.rfl⟩⟩

theorem first_extract_frame :
    Frame (Extract (Projective.form (KernelEdges K) e true)) e f o := by
  let J := Projective.form (KernelEdges K) e true
  have g := extract_edges J
  have m := first_frame d
  have site := site_under g (fun _ => filter_transport (BinaryLabel J))
    (motion_site (first_unit d).1)
  obtain ⟨a,ra,k⟩ := m.meeting
  refine ⟨(g.origin _).mp m.origin,⟨a,(g.radial _ _).mp ra,(g _ _).mp k⟩,
    fun x => (g _ _).symm.trans ((m.reciprocity x).trans (g _ _)),
    (g.same _ _ _).mp m.transverse,?_,?_,site.2.2.2,site.2.2.1,?_,?_⟩
  · intro _ _ r s h
    exact m.distinguish _ _ ((g.radial _ _).mpr r)
      ((g.same _ _ _).mpr s) ((g.same _ _ _).mpr h)
  · intro x
    exact (m.observe x).imp (g.same _ _ _).mp (fun ⟨_,r,t⟩ =>
      ⟨_,(g.radial _ _).mp r,(g _ _).mp t⟩)
  · intro x
    exact (g.radial _ _).symm.trans ((m.orbit x).trans (or_congr (g.origin _)
      (exists_congr fun M => exists_congr fun N =>
        and_congr (first_extract_actions d M N).symm Iff.rfl)))
  · intro M N h
    exact (first_extract_actions d N M).mpr (m.swap M N ((first_extract_actions d M N).mp h))

theorem first_extract_rows (u v : X) :
    ConstantRow (Extract (Projective.form (KernelEdges K) e true)) u v ↔ u=o ∧ v=e := by
  apply (extract_rows u v).symm.trans
  apply ((first_example d).1.labels u v).symm.trans
  exact ⟨(datum_sound d).constant v,fun ⟨h,k⟩ => h.symm ▸ k.symm ▸ (datum_sound d).row⟩

theorem first_expansion :
    Agree K (Expand (Extract (Projective.form (KernelEdges K) e true))) := by
  let J := Projective.form (KernelEdges K) e true
  have h := first_edges d.spine d.anchor
  have g : Equivalent (KernelEdges (Extract J)) (KernelEdges K) :=
    fun x y => ((extract_edges J x y).symm.trans (h x y).symm)
  have anc := anchor_under g.reverse d.anchor
  have ref := frame_scan (first_extract_frame d) g (fixed_datum.mpr d)
  intro x y z
  constructor
  · intro k a b c m r
    obtain ⟨rfl,rfl⟩ := (first_extract_rows d c a).mp r
    exact (walk_scan m anc x y z).mpr
      ((walk_scan (first_extract_frame d) anc x y z).mp ((ref x y z).mpr k))
  · exact fun l => (ref x y z).mp
      (l e f o (first_extract_frame d) ((first_extract_rows d o e).mpr ⟨rfl,rfl⟩))

theorem first_obstruction :
    let J := Projective.form (KernelEdges K) e true
    Markable (Extract J) ∧
    (∀ u v, ConstantRow (Extract J) u v → Survives (Extract J) J u) ∧
    SameObservations K J ∧
    (∀ x y q t, Ratios K e f o x y q t ↔ Ratios J e f o x y q t) ∧
    ¬ Conserves J e f o ∧ ¬ Recovered J ∧ ¬ ReproductionLaw J ∧
    ¬ Agree J (Expand (Extract J)) := by
  let J := Projective.form (KernelEdges K) e true
  have obs := (first_example d).1
  have fail : ¬ Recovered J := by
    rintro ⟨a,b,c,h⟩
    exact first_not_data d.spine d.anchor a b c (pencil_data_iff.mpr (fixed_datum.mp h))
  refine ⟨⟨e,f,o,first_extract_frame d,(first_extract_rows d o e).mpr ⟨rfl,rfl⟩⟩,
    ?_,obs,(datum_frame d).same_ratios (first_frame d) obs.incidence,?_,fail,
    fun h => fail (reproduction_iff.mp h),?_⟩
  · intro u v r
    obtain rfl := ((first_extract_rows d u v).mp r).1
    exact fun M N => (first_extract_actions d M N).mp
  · exact fun c => fail ⟨e,f,o,fixed_iff.mpr (whole_motion.mpr ⟨(first_unit d).1,c⟩)⟩
  · exact fun g => first_distinct (pencil_data_iff.mpr d)
      (fun x y z => (first_expansion d x y z).trans (g x y z).symm)

#print axioms first_extract_actions
#print axioms first_extract_frame
#print axioms first_extract_rows
#print axioms first_expansion
#print axioms first_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
