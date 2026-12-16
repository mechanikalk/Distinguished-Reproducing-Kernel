import NativeIncidenceHeightRecover

/-! The height table depends only on incidence and the marked unit.
Transport the whole family of possible rows at each stage by pointwise
agreement, so that the final obstruction to another cut also transfers. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw

variable {X : Type} {K L : X → X → X → Prop} {Q R M N : X → X → Prop}
variable {e f o i k x y z : X} {F G : (X → Prop) → Prop}

theorem narrow_along (a : Equivalent Q R) (b : ∀ U, F U ↔ G U) (V : X → Prop) :
    Narrow Q F V ↔ Narrow R G V := by
  refine exists_congr fun U => and_congr (b U) ?_
  refine exists_congr fun x => exists_congr fun y => and_congr Iff.rfl
    (and_congr (not_congr (a x y)) (forall_congr' fun t => ?_))
  have hit := and_congr (Iff.rfl (a:=U t)) (a x t)
  exact ⟨fun h => h.trans hit,fun h => h.trans hit.symm⟩

theorem RowStages.move (h : RowStages Q M e F z) (a : Equivalent Q R) (m : Equivalent M N) :
    ∃ G, RowStages R N e G z ∧ ∀ U, F U ↔ G U := by
  apply h (fun H w => ∃ J, RowStages R N e J w ∧ ∀ U, H U ↔ J U)
    ⟨_,RowStages.seed R N e,fun _ => Iff.rfl⟩
  rintro H u v ⟨J,t,b⟩ ⟨V,r⟩ uv
  have c := narrow_along a b
  exact ⟨_,t.more ⟨V,(c V).mp r⟩ ((m u v).mp uv),c⟩

theorem RowReading.move (h : RowReading Q e x y F z) (a : Equivalent Q R) :
    ∃ G, RowReading R e x y G z ∧ ∀ U, F U ↔ G U := by
  obtain ⟨b,⟨t,pair,add⟩,path⟩ := h
  have mul : Equivalent (fun u v => Projective.times Q e u b v)
      (fun u v => Projective.times R e u b v) := fun u v => a.times e u b v
  obtain ⟨G,r,c⟩ := path.move a mul
  exact ⟨G,⟨b,⟨t,(a.pairing e x y t).mp pair,(a.plus e e t b).mp add⟩,r⟩,c⟩

theorem RowReading.move_end (h : RowReading Q e x y F z) (a : Equivalent Q R)
    (stop : ¬ ∃ V, Narrow Q F V) :
    ∃ G, RowReading R e x y G z ∧ ¬ ∃ V, Narrow R G V := by
  obtain ⟨G,r,b⟩ := h.move a
  exact ⟨G,r,fun ⟨V,v⟩ => stop ⟨V,(narrow_along a b V).mpr v⟩⟩

theorem incidence_table_along (a : Equivalent (Links K) (Links L))
    (u : ∀ x, AtUnit K x ↔ AtUnit L x) : Agree (HeightTable K) (HeightTable L) := by
  intro x y z
  refine exists_congr fun e => and_congr (u e) ?_
  exact ⟨fun ⟨_,h,stop⟩ => h.move_end a stop,
    fun ⟨_,h,stop⟩ => h.move_end a.reverse stop⟩

theorem OrbitSource.incidence_repeat (s : OrbitSource K e f o) :
    Agree (HeightTable (HeightTable K)) (HeightTable K) :=
  incidence_table_along s.height_links.reverse
    (fun u => (s.height_marks u).trans (s.unit_only u).symm)

theorem OrbitSource.incidence_same (s : OrbitSource K e f o) (t : OrbitSource L e i k)
    (a : Equivalent (Links K) (Links L)) : Agree (HeightTable K) (HeightTable L) :=
  incidence_table_along a (fun u => (s.unit_only u).trans (t.unit_only u).symm)

#print axioms narrow_along
#print axioms RowStages.move
#print axioms RowReading.move
#print axioms RowReading.move_end
#print axioms incidence_table_along
#print axioms OrbitSource.incidence_repeat
#print axioms OrbitSource.incidence_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
