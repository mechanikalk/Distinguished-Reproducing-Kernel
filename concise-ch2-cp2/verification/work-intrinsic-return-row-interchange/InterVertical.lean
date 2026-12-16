import InterAlgebra

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Every scalar action preserves the line through the transverse mark. -/
theorem dc_av_aligned (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    Aligned Q f x := by
  rcases af with ⟨_,xo⟩|⟨_,_,p,_,fx⟩
  · exact am_along (rw_align (zero_axis (dc_ra_origin w))) (am_rev xo)
  exact p.1.aligned fx

/-- Scalar coordinates on the transverse line are unique. The difference
    of two coordinates acts as zero on f only if it is itself zero. -/
theorem dc_av_unique (w : dc_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) :
    SameRow Q x y ↔ SameRow Q a b := by
  refine ⟨fun xy => ?_,fun ab => dc_am_congr w af bf ab am_refl⟩
  have g := dc_an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨d,bd,db⟩ := g.inverse b
  obtain ⟨j,yj,_⟩ := g.inverse y
  have nb := (dc_an_left w en).mpr bd
  have df := dc_am_compose w nb bf ((dc_an_left w en).mpr yj)
  obtain ⟨r,dr⟩ := g.reversible.total d a
  have rr := dc_an_sum_axis w (dc_ad_axis w df) (dc_ad_axis w af) dr
  obtain ⟨s,rs,_⟩ := dc_am_total w rr f
  have jx := dc_ad_right w g dr df af rs
  have jo := (dc_ag_rows w am_refl xy am_refl).mp jx
  have so := g.single jo (dc_an_swap w yj)
  have ro := ((dc_am_zero w rs).mp so).resolve_right
    (fun fo => dc_af_live w ((dc_am_is_zero w).mpr fo))
  exact g.cancel dr db ro

/-- The transverse mark admits a contact at the same sign as the unit.
    A contact symmetry respects negation even when it changes scalars. -/
theorem dc_av_anchor (w : dc_marked Q e o f M D P) :
    ∃ k z, am_mul Q e o k f z ∧ Q k e ∧ Q z f := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  obtain ⟨n,en,_⟩ := (dc_an_group w).inverse e
  rcases dc_an_contact w en with ee|ne
  · exact ⟨e,f,am_one_left,ee,(d.edge fe fe).mpr ee⟩
  obtain ⟨z,zn⟩ := d.right n
  exact ⟨n,z,(dc_an_left w en).mpr (dc_an_bridge w d.flip en fe zn),
    ne,(d.edge zn fe).mpr ne⟩

/-- On either line a contact with its mark determines a single row. -/
theorem dc_av_unit (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    Q x f ↔ Q a e := by
  obtain ⟨k,z,kf,ke,zf⟩ := dc_av_anchor w
  have same := dc_av_unique w af kf
  rcases af with ⟨ao,xo⟩|⟨_,_,p,ea,fx⟩
  · exact ⟨fun xf => (dc_ra_origin w f ((xo f).mp xf)).elim,
      fun ae => (dc_ra_origin w e ((ao e).mp ae)).elim⟩
  have zx := (p.1.2.2 fx z).mp (total_aligned_flip (dc_av_aligned w kf))
  have ka := (p.1.2.2 ea k).mp (total_aligned_flip (dc_ad_axis w kf))
  exact ⟨fun xf => (same.mp (am_rev (ge_touch zx zf xf)) e).mpr ke,
    fun ae => (same.mpr (am_rev (ge_touch ka ke ae)) f).mpr zf⟩

/-- Move one factor across the contact using its adjoint. The remaining
    factor can be tested at either mark with the preceding unit test. -/
theorem dc_av_contact (w : dc_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) : Q x y ↔ Q a b := by
  have rb := dc_ad_axis w bf
  obtain ⟨t,rt,_,tb,_⟩ := dc_am_star_total w rb
  obtain ⟨r,tr,_⟩ := dc_am_total w rt a
  obtain ⟨s,ts,_⟩ := dc_am_total w rt x
  exact (dc_am_adjoint w tb ts bf).symm.trans
    ((dc_av_unit w (dc_am_compose w tr af ts)).trans
      (dc_am_adjoint w tb tr (dc_am_one_right w rb)))

/-- Coverage follows from the paired orbit on the line through f.
    There is no requirement that D send a coordinate to its scalar. -/
theorem dc_av_cover (w : dc_marked Q e o f M D P) (fx : Aligned Q f x) :
    ∃ b, am_mul Q e o b f x := by
  rcases dc_ag_classify w x with ox|⟨k,xk⟩
  · exact ⟨o,.inl ⟨am_refl,(dc_am_is_zero w).mp ox⟩⟩
  obtain ⟨_,_,h,xf⟩ := dc_af_orbit w (dc_af_live w) (fun h => h k xk) fx
  obtain ⟨b,eb⟩ := h.1.1 e
  exact ⟨b,am_of h eb xf⟩

theorem dc_av_read (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) : Same Q e z a ∧ Same Q f z x := by
  have g := dc_ag_group w (dc_ra_slides w) (dc_ra_four w)
  have ex := (dc_rsl_reverse_line w x).mpr (dc_av_aligned w af)
  have fa := (dc_rs_line w g.origin a).mpr ra
  have exo : Same Q e x o := fun t rt =>
    ⟨fun h => (ex t rt h).elim,fun h => (g.origin t h).elim⟩
  have fao : Same Q f a o := fun t rt =>
    ⟨fun h => (fa t rt h).elim,fun h => (g.origin t h).elim⟩
  exact ⟨g.reversible.compatible (pmx_live w.1 (dc_ra_step w)) (fun _ _ => Iff.rfl)
    exo s (g.reversible.zero g.origin a).2,
    g.reversible.compatible (dc_af_live w) fao (fun _ _ => Iff.rfl) s
      (g.reversible.zero g.origin x).1⟩

theorem dc_av_test (w : dc_marked Q e o f M D P) (s : Same Q k x y)
    (r : Aligned Q k t) : Q x t ↔ Q y t := by
  obtain ⟨a,ra,row⟩ := r
  exact (rw_column w.1 row).symm.trans ((s a ra).trans (rw_column w.1 row))

theorem dc_av_project (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (rt : Aligned Q e t) :
    Q z t ↔ Q a t :=
  dc_av_test w (dc_av_read w s af ra).1 rt

theorem dc_av_second (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (tf : am_mul Q e o t f y) :
    Q z y ↔ Q b t :=
  (dc_av_test w (dc_av_read w s af ra).2 (dc_av_aligned w tf)).trans (dc_av_contact w af tf)

/-- Every row decomposes as a horizontal scalar plus a vertical scalar
    acting on the transverse mark. -/
theorem dc_av_coordinates (w : dc_marked Q e o f M D P) (z : X) :
    ∃ a b x, Aligned Q e a ∧ Aligned Q e b ∧ am_mul Q e o b f x ∧ IntrinsicSum Q a x z := by
  have g := dc_ag_group w (dc_ra_slides w) (dc_ra_four w)
  obtain ⟨a,fa,ea⟩ := dc_af_foot w z
  have ra := (dc_rs_line w g.origin a).mp (fun t rt h => g.origin t ((fa t rt).mpr h))
  obtain ⟨x,s⟩ := g.reversible.onto a z
  have exo := g.reversible.back (pmx_live w.1 (dc_ra_step w)) s (g.reversible.zero g.origin a).2 ea
  have fx := (dc_rsl_reverse_line w x).mp (fun t rt h => g.origin t ((exo t rt).mp h))
  obtain ⟨b,bf⟩ := dc_av_cover w fx
  exact ⟨a,b,x,ra,dc_ad_axis w bf,bf,s⟩

theorem dc_av_separate (w : dc_marked Q e o f M D P) : Generation.Separates Q e f := by
  apply dc_af_separate w (pmx_live w.1 (dc_ra_step w)) (dc_af_live w)
  intro ef
  have ff := (dc_rs_line w (dc_ra_origin w) f).mpr ef
  have fe := w.2.2.2.2.2.1
  have ee := rr_quiet w.2.2.2.2.1 fe fe ff
  exact dc_ra_origin w e (((pmx_contact w.1 (dc_ra_step w) w.2.2.2.1).2 _ _ w.2.2.1).mpr ee)

/-- The two scalar readings classify rows, allowing arbitrary repeated
    names in the original state and in either coordinate. -/
theorem dc_av_same (w : dc_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a)
    (r : IntrinsicSum Q c y u) (df : am_mul Q e o d f y) (rc : Aligned Q e c) :
    SameRow Q z u ↔ SameRow Q a c ∧ SameRow Q b d := by
  have g := dc_ag_group w (dc_ra_slides w) (dc_ra_four w)
  constructor
  · intro zu
    have ea := (dc_av_read w s bf ra).1
    have ec := (dc_av_read w r df rc).1
    have fa := (dc_rs_line w g.origin a).mpr ra
    have fc := (dc_rs_line w g.origin c).mpr rc
    have ac := dc_av_separate w
      (show Same Q e a c from fun t rt =>
        (ea t rt).symm.trans ((zu t).trans (ec t rt)))
      (fun t rt => ⟨fun h => (fa t rt h).elim,fun h => (fc t rt h).elim⟩)
    have cy := (dc_ag_rows w ac am_refl am_refl).mpr r
    exact ⟨ac,(dc_av_unique w bf df).mp (g.cancel s cy zu)⟩
  rintro ⟨ac,bd⟩
  exact g.single s ((dc_ag_rows w ac ((dc_av_unique w bf df).mpr bd) am_refl).mpr r)

#print axioms dc_av_aligned
#print axioms dc_av_unique
#print axioms dc_av_anchor
#print axioms dc_av_unit
#print axioms dc_av_contact
#print axioms dc_av_cover
#print axioms dc_av_read
#print axioms dc_av_test
#print axioms dc_av_project
#print axioms dc_av_second
#print axioms dc_av_coordinates
#print axioms dc_av_separate
#print axioms dc_av_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
