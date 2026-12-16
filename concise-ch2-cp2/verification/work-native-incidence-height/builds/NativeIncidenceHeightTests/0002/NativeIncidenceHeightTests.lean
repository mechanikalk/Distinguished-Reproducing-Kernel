import NativeIncidenceHeightTrack

/-! Two independent restrictions on the observed diagonal. One forbids overrun. The other rules out early labels. Neither mentions a prescribed path length. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

def UnitReading (K : X → X → X → Prop) (F : (X → Prop) → Prop) (t : X) :=
  ∃ e o h, AtUnit K e ∧ Origin (Links K) o ∧ HeightFactor K e e e h ∧
    RowStages (Links K) (fun u v => SymmetryProduct K e o u h v) e F t

def WithinHeight (K : X → X → X → Prop) :=
  ∀ e z, AtUnit K e → K e e z → ∃ F, UnitReading K F z

def FillsHeight (K : X → X → X → Prop) :=
  ∀ e z, AtUnit K e → K e e z → ∀ F, CanNarrow (Links K) F → ¬ UnitReading K F z

theorem OrbitSource.unit_reading (s : OrbitSource K e f o) (F : (X → Prop) → Prop) (t : X) :
    UnitReading K F t ↔ ∃ h, HeightFactor K e e e h ∧
      RowStages (Links K) (fun u v => SymmetryProduct K e o u h v) e F t := by
  constructor
  · rintro ⟨i,j,h,u,r,v⟩
    obtain rfl := (s.unit_only i).mp u
    obtain rfl := s.site.2.2.pin r
    exact ⟨h,v⟩
  rintro ⟨h,v⟩
  exact ⟨e,o,h,(s.unit_only e).mpr rfl,s.site.2.2.origin,v⟩

theorem OrbitSource.unit_end (s : OrbitSource K e f o) (z : X) :
    HeightTable K e e z ↔ ∃ F, UnitReading K F z ∧ ¬ CanNarrow (Links K) F := by
  apply (s.height_at e e z).trans
  constructor
  · rintro ⟨b,v,F,path,stop⟩
    exact ⟨F,(s.unit_reading F z).mpr ⟨b,v,path⟩,stop⟩
  rintro ⟨F,r,n⟩
  obtain ⟨_,h,l⟩ := (s.unit_reading F z).mp r
  exact ⟨_,h,_,l,n⟩

theorem OrbitSource.unit_suffices (s : OrbitSource K e f o)
    (lift : ∀ z, K e e z → HeightTable K e e z) : Agree K (HeightTable K) := by
  obtain ⟨w,site,p⟩ := s.site
  obtain ⟨a,_,_,B,g⟩ := id s
  have v : Expansion (Links K) K e f o B :=
    expand_at site (fun _ _ => Or.inl) a.1.populated
      (fun x y z => (g.read x y z).trans (path_evolve p w B x y z))
  intro x y z
  constructor
  · intro k
    obtain ⟨h,t,b,tick,stop,entry,path⟩ := (v.2.2.2 x y z).mp k
    have live := v.positive tick stop path
    have lab := (v.2.2.2 e e t).mpr ⟨h,t,h,tick,stop,tick,live.diagonal⟩
    exact (s.height_evolve _ _ _).mp ⟨h,t,b,tick,(s.height_at _ _ _).mp (lift _ lab),entry,path⟩
  intro out
  obtain ⟨h,t,tick,stop,live⟩ := v.path
  obtain ⟨i,l,b,d,term,entry,run⟩ := (s.height_evolve x y z).mpr out
  have lab := (v.2.2.2 e e t).mpr ⟨h,t,h,tick,stop,tick,live.diagonal⟩
  obtain ⟨_,_,_,only⟩ := s.height_value e e
  have eq := (only _ ((s.height_at _ _ _).mpr term)).trans (only _ (lift t lab)).symm
  exact (v.2.2.2 _ _ _).mpr ⟨i,l,b,d,eq.symm ▸ stop,entry,run⟩

theorem OrbitSource.height_sufficient (s : OrbitSource K e f o)
    (cap : WithinHeight K) (full : FillsHeight K) : Agree K (HeightTable K) := by
  apply s.unit_suffices
  intro z k
  have u := (s.unit_only e).mpr rfl
  obtain ⟨F,r⟩ := cap e z u k
  exact (s.unit_end z).mpr ⟨F,r,fun n => full e z u k F n r⟩

#print axioms UnitReading
#print axioms WithinHeight
#print axioms FillsHeight
#print axioms OrbitSource.unit_reading
#print axioms OrbitSource.unit_end
#print axioms OrbitSource.unit_suffices
#print axioms OrbitSource.height_sufficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
