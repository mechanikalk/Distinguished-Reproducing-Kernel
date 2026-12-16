import NativeIncidenceHeightDepth

/-! Read the unit from the table and advance a paired motion once for each strict restriction of the candidate points. No chosen frame or degree occurs in HeightTable. -/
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

def RowReading (Q : X → X → Prop) (e x y : X) (F : (X → Prop) → Prop) (z : X) :=
  ∃ b, (∃ a, Projective.pairing Q e x y a ∧ Projective.plus Q e e a b) ∧
    RowStages Q (fun u v => Projective.times Q e u b v) e F z

def HeightTable (K : X → X → X → Prop) (x y z : X) :=
  ∃ e, AtUnit K e ∧ ∃ F, RowReading (Links K) e x y F z ∧ ¬ ∃ V, Narrow (Links K) F V

theorem stages_equiv (d : Equivalent M N) (F : (X → Prop) → Prop) :
    RowStages Q M e F z ↔ RowStages Q N e F z :=
  ⟨fun h R init step => h R init fun G i j r n m => step G i j r n ((d i j).mp m),
   fun h R init step => h R init fun G i j r n m => step G i j r n ((d i j).mpr m)⟩

theorem OrbitSource.height_factor (s : OrbitSource K e f o) (x y b : X) :
    (∃ a, SymmetryPairing K e x y a ∧ Radial (Links K) e b ∧ IntrinsicSum (Links K) e a b) ↔
      JointEntry K e f o x y b := by
  have p := s.site.2.2
  have add := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨a,v,rb,sum⟩
    obtain ⟨_,m,me⟩ := p.axis_slide (show Radial (Links K) e e from .inl rfl)
    obtain ⟨_,mb⟩ := m.total a
    have step := shifted_increment p (slide_relation m) me v.1 mb
    have eq := p.incidence.single p.moves step ((add e a b).mp ⟨.inl rfl,v.1,rb,sum⟩)
    exact ⟨_,_,v,m,me,eq ▸ mb⟩
  rintro ⟨a,M,v,m,me,mb⟩
  exact ⟨a,v,((add _ _ _).mpr (shifted_increment p (slide_relation m) me v.1 mb)).2.2⟩

theorem OrbitSource.paired_reading (s : OrbitSource K e f o)
    (x y : X) (F : (X → Prop) → Prop) (z : X) :
    RowReading (Links K) e x y F z ↔ ∃ b, JointEntry K e f o x y b ∧
      RowStages (Links K) (fun u v => SymmetryProduct K e o u b v) e F z := by
  have p := s.site.2.2
  have axis := s.site.1.2.2.1
  refine exists_congr fun b => and_congr (Iff.trans ?_ (s.height_factor x y b)) ?_
  · refine exists_congr fun a => ?_
    have pair := axis_pairing p axis x y a
    exact ⟨fun ⟨h,add⟩ => ⟨pair.mpr h,add.2.2⟩,
      fun ⟨h,add⟩ => ⟨pair.mp h,.inl rfl,h.1,add⟩⟩
  exact stages_equiv (fun u v => (p.incidence.projective_times p.moves u b v).trans
    ((axis_product p axis u b v).symm)) F

theorem OrbitSource.height_at (s : OrbitSource K e f o) (x y z : X) :
    HeightTable K x y z ↔ ∃ b, JointEntry K e f o x y b ∧
      ∃ F, RowStages (Links K) (fun u v => SymmetryProduct K e o u b v) e F z ∧
        ¬ ∃ V, Narrow (Links K) F V := by
  constructor
  · rintro ⟨i,u,F,r,n⟩
    have eq := (s.unit_only i).mp u
    subst i
    obtain ⟨_,m,t⟩ := (s.paired_reading x y F z).mp r
    exact ⟨_,m,_,t,n⟩
  rintro ⟨b,m,F,t,n⟩
  exact ⟨e,(s.unit_only e).mpr rfl,F,(s.paired_reading x y F z).mpr ⟨b,m,t⟩,n⟩

theorem OrbitSource.factor_value (s : OrbitSource K e f o) (x y : X) :
    AxisValue (Links K) e (JointEntry K e f o x y) := by
  have p := s.site.2.2
  have same (b : X) := joint_entry p s.site.1 x y b
  obtain ⟨b,h⟩ := entry_total p x y
  have k := (same b).mpr h
  obtain ⟨_,_,rb,_⟩ := (s.height_factor _ _ _).mpr k
  exact ⟨b,rb,k,fun _ u => entry_unique p ((same _).mp u) h⟩

theorem OrbitSource.product_at_height (s : OrbitSource K e f o) (rb : Radial (Links K) e b) :
    (∃ F, RowStages (Links K) (fun u v => SymmetryProduct K e o u b v) e F z ∧
      ¬ ∃ V, Narrow (Links K) F V) ↔
      ∃ t, Times (Links K) e f b b t ∧ Times (Links K) e f t b z := by
  have p := s.site.2.2
  have mul := axis_product p s.site.1.2.2.1
  apply (at_height_iff p s.unsigned.1 _ z).trans
  constructor
  · rintro ⟨x,y,i,j,k⟩
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp i) (p.unit_left rb)
    exact ⟨y,(mul _ _ _).mp j,(mul _ _ _).mp k⟩
  rintro ⟨t,i,j⟩
  exact ⟨b,t,(mul _ _ _).mpr (p.unit_left rb),(mul _ _ _).mpr i,(mul _ _ _).mpr j⟩

theorem OrbitSource.height_value (s : OrbitSource K e f o) (x y : X) :
    AxisValue (Links K) e (HeightTable K x y) := by
  have p := s.site.2.2
  obtain ⟨b,r,v,only⟩ := s.factor_value x y
  obtain ⟨i,m⟩ := p.product r r
  obtain ⟨z,n⟩ := p.product (PencilMoves.product_axis m) r
  refine ⟨z,PencilMoves.product_axis n,(s.height_at _ _ _).mpr
    ⟨b,v,(s.product_at_height r).mpr ⟨_,m,n⟩⟩,?_⟩
  intro t h
  obtain ⟨a,q,w⟩ := (s.height_at _ _ _).mp h
  obtain rfl := only a q
  obtain ⟨j,l,k⟩ := (s.product_at_height r).mp w
  obtain rfl := p.incidence.rays.single l m
  exact p.incidence.rays.single k n

#print axioms RowReading
#print axioms HeightTable
#print axioms stages_equiv
#print axioms OrbitSource.height_factor
#print axioms OrbitSource.paired_reading
#print axioms OrbitSource.height_at
#print axioms OrbitSource.factor_value
#print axioms OrbitSource.product_at_height
#print axioms OrbitSource.height_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
