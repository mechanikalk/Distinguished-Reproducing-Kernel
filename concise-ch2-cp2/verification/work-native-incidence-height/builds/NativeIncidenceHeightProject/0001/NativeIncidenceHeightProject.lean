import NativeIncidenceHeightRecover

/-! Compute the table directly from incidence and the marked unit.
When incidence is unchanged, transport the entire family of remaining
rows at each stage, without identifying extensionally equal predicates. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw

variable {X : Type} {K L : X → X → X → Prop} {Q R M N : X → X → Prop}
variable {e f o i k z : X} {F G : (X → Prop) → Prop}

def IncidenceAt (Q : X → X → Prop) (e x y z : X) :=
  ∃ b, (∃ a, Projective.pairing Q e x y a ∧ Projective.plus Q e e a b) ∧
    AtHeight Q (fun u v => Projective.times Q e u b v) e z

def IncidenceTable (K : X → X → X → Prop) (x y z : X) :=
  ∃ e, AtUnit K e ∧ IncidenceAt (Links K) e x y z

theorem row_cut_along (a : Equivalent Q R) (U V : X → Prop) : RowCut Q U V ↔ RowCut R U V := by
  refine exists_congr fun x => exists_congr fun y => and_congr Iff.rfl
    (and_congr (not_congr (a x y)) (forall_congr' fun t => ?_))
  have hit := and_congr (Iff.rfl (a:=U t)) (a x t)
  exact ⟨fun h => h.trans hit,fun h => h.trans hit.symm⟩

theorem narrow_along (a : Equivalent Q R) (b : ∀ U, F U ↔ G U) (V : X → Prop) :
    Narrow Q F V ↔ Narrow R G V :=
  exists_congr fun U => and_congr (b U) (row_cut_along a U V)

theorem RowStages.move (h : RowStages Q M e F z) (a : Equivalent Q R) (m : Equivalent M N) :
    ∃ G, RowStages R N e G z ∧ ∀ U, F U ↔ G U := by
  apply h (fun H x => ∃ J, RowStages R N e J x ∧ ∀ U, H U ↔ J U)
    ⟨FullRow,RowStages.seed R N e,fun _ => Iff.rfl⟩
  rintro H x y ⟨J,t,b⟩ ⟨V,v⟩ xy
  have c := narrow_along a b
  exact ⟨_,t.more ⟨V,(c V).mp v⟩ ((m x y).mp xy),c⟩

theorem AtHeight.move (h : AtHeight Q M e z) (a : Equivalent Q R) (m : Equivalent M N) :
    AtHeight R N e z := by
  obtain ⟨_,t,stop⟩ := h
  obtain ⟨_,r,b⟩ := t.move a m
  exact ⟨_,r,fun ⟨V,v⟩ => stop ⟨V,(narrow_along a b V).mpr v⟩⟩

theorem at_height_along (a : Equivalent Q R) (m : Equivalent M N) (e z : X) :
    AtHeight Q M e z ↔ AtHeight R N e z :=
  ⟨fun h => h.move a m,fun h => h.move a.reverse m.reverse⟩

theorem incidence_at_along (a : Equivalent Q R) (e : X) :
    Agree (IncidenceAt Q e) (IncidenceAt R e) := by
  intro x y z
  exact exists_congr fun b => and_congr
    (exists_congr fun t => and_congr (a.pairing e x y t) (a.plus e e t b))
    (at_height_along a (fun u v => a.times e u b v) e z)

theorem incidence_table_along (a : Equivalent (Links K) (Links L))
    (u : ∀ x, AtUnit K x ↔ AtUnit L x) : Agree (IncidenceTable K) (IncidenceTable L) :=
  fun x y z => exists_congr fun e => and_congr (u e) (incidence_at_along a e x y z)

theorem OrbitSource.incidence_at (s : OrbitSource K e f o) :
    Agree (IncidenceAt (Links K) e) (HeightAt K e o) := by
  have p := s.site.2.2
  have axis := s.site.1.2.2.1
  intro x y z
  refine exists_congr fun b => and_congr (exists_congr fun a => ?_) ?_
  · have pair := axis_pairing p axis x y a
    exact ⟨fun ⟨h,add⟩ => ⟨pair.mpr h,add.2.2⟩,
      fun ⟨h,add⟩ => ⟨pair.mp h,.inl rfl,h.1,add⟩⟩
  apply at_height_along (fun _ _ => Iff.rfl)
  intro u v
  exact (p.incidence.projective_times p.moves u b v).trans ((axis_product p axis u b v).symm)

theorem OrbitSource.incidence_table (s : OrbitSource K e f o) :
    Agree (IncidenceTable K) (HeightTable K) := by
  intro x y z
  refine Iff.trans ?_ ((s.incidence_at x y z).trans (s.height_at x y z).symm)
  constructor
  · rintro ⟨u,m,h⟩
    exact (s.unit_only u).mp m ▸ h
  exact fun h => ⟨e,(s.unit_only e).mpr rfl,h⟩

theorem incidence_links_agree (h : Agree K L) : Equivalent (Links K) (Links L) := by
  have edges : Equivalent (KernelEdges K) (KernelEdges L) :=
    fun x y => exists_congr fun a => exists_congr fun b =>
      and_congr (h x y a) (forall_congr' fun t => h a t b)
  exact fun x y => or_congr (edges x y) (edges y x)

theorem incidence_marks_agree (h : Agree K L) (x : X) : AtUnit K x ↔ AtUnit L x :=
  exists_congr fun z => and_congr ((incidence_links_agree h).origin z) (h z z x)

theorem OrbitSource.incidence_links (s : OrbitSource K e f o) :
    Equivalent (Links K) (Links (IncidenceTable K)) :=
  fun x y => (s.height_links x y).trans ((incidence_links_agree s.incidence_table x y).symm)

theorem OrbitSource.incidence_marks (s : OrbitSource K e f o) (x : X) :
    AtUnit (IncidenceTable K) x ↔ x=e :=
  (incidence_marks_agree s.incidence_table x).trans (s.height_marks x)

theorem OrbitSource.incidence_repeat (s : OrbitSource K e f o) :
    Agree (IncidenceTable (IncidenceTable K)) (IncidenceTable K) :=
  incidence_table_along s.incidence_links.reverse
    (fun x => (s.incidence_marks x).trans (s.unit_only x).symm)

theorem OrbitSource.incidence_same (s : OrbitSource K e f o) (t : OrbitSource L e i k)
    (a : Equivalent (Links K) (Links L)) : Agree (IncidenceTable K) (IncidenceTable L) :=
  incidence_table_along a (fun x => (s.unit_only x).trans (t.unit_only x).symm)

#print axioms IncidenceAt
#print axioms IncidenceTable
#print axioms row_cut_along
#print axioms narrow_along
#print axioms RowStages.move
#print axioms AtHeight.move
#print axioms at_height_along
#print axioms incidence_at_along
#print axioms incidence_table_along
#print axioms OrbitSource.incidence_at
#print axioms OrbitSource.incidence_table
#print axioms incidence_links_agree
#print axioms incidence_marks_agree
#print axioms OrbitSource.incidence_links
#print axioms OrbitSource.incidence_marks
#print axioms OrbitSource.incidence_repeat
#print axioms OrbitSource.incidence_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
