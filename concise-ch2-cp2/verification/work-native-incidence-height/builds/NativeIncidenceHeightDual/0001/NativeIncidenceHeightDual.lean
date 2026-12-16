import NativeIncidenceHeightSelection

/-! Construct the opposite comparison by reflection and the paired inverse. Compare both with the independent change of chart and prove exact joint selection. -/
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

def HeightPartner (K : X → X → X → Prop) (x y z : X) :=
  ∃ e o v a, AtUnit K e ∧ Origin (Links K) o ∧ IntrinsicSum (Links K) y v o ∧
    HeightTable K x v a ∧ ((Origin (Links K) a ∧ Origin (Links K) z) ∨ SymmetryInverse K e a z)

theorem OrbitSource.height_volume (s : OrbitSource K e f o) :
    Agree (HeightTable K) (ChartVolume (Links K) e f o) := by
  have g := dual_tests_start.mp s.diagonal.tests
  exact fun x y z => (s.height_dual x y z).trans (chart_dual g x y z).symm

theorem OrbitSource.height_opposite (s : OrbitSource K e f o) :
    Agree (HeightPartner K) (ChartPartner (Links K) e f o) := by
  have p := s.site.2.2
  have test := chart_test.mpr (dual_tests_start.mp s.diagonal.tests)
  have inv (a z : X) : SymmetryInverse K e a z ↔ CentreMul (Links K) e f o a z e :=
    (s.chart_inverse_product a z).trans ((axis_product p s.site.1.2.2.1 a z e).trans
      ((p.incidence.projective_times p.moves a z e).symm.trans (centre_mul p a z e).symm))
  intro x y z
  constructor
  · rintro ⟨i,j,v,a,u,r,m,n,h⟩
    have ei := (s.unit_only i).mp u
    have oj := p.pin r
    subst i j
    exact (partner_inverse test ((point_shift p _ _ _).mpr m)
      ((s.height_volume _ _ _).mp n) z).mpr (h.imp_right (inv _ _).mp)
  intro out
  obtain ⟨v,m⟩ := (sum_laws p).reversible.onto y o
  obtain ⟨a,_,n,_⟩ := s.height_value x v
  have h := (partner_inverse test ((point_shift p _ _ _).mpr m)
    ((s.height_volume _ _ _).mp n) z).mp out
  exact ⟨e,o,v,a,(s.unit_only e).mpr rfl,p.origin,m,n,h.imp_right (inv _ _).mpr⟩

theorem OrbitSource.height_negative (s : OrbitSource K e f o) :
    Agree (HeightPartner K) (Dual (Links K) e false) :=
  fun x y z => (s.height_opposite x y z).trans
    (chart_partner (chart_test.mpr (dual_tests_start.mp s.diagonal.tests)) x y z)

theorem OrbitSource.height_partners (s : OrbitSource K e f o) :
    Partners (HeightTable K) (HeightPartner K) e f o :=
  regenerate s.site.2.2 s.unsigned.1 s.unsigned.2 s.height_dual s.height_negative

theorem OrbitSource.joint_partners (s : OrbitSource K e f o) :
    Partners K (HeightPartner K) e f o ↔ WithinHeight K ∧ FillsHeight K := by
  refine ⟨fun v => s.bounds_iff.mpr (datum_returns_at v.1),fun ⟨l,r⟩ => ?_⟩
  exact regenerate s.site.2.2 s.unsigned.1 s.unsigned.2
    (fun x y z => (s.height_sufficient l r x y z).trans (s.height_dual x y z)) s.height_negative

theorem joint_partners_iff : Partners K L e f o ↔ JointHeight K e f o ∧ Agree L (HeightPartner K) := by
  constructor
  · intro g
    have t := datum_returns_at g.1
    have r := joint_height_iff.mpr t
    have v := t.source.joint_partners.mpr (t.source.bounds_iff.mpr t)
    have h := g.1.partner.2
    exact ⟨r,fun x y z => (h L g x y z).trans (h _ v x y z).symm⟩
  rintro ⟨r,a⟩
  have t := joint_height_iff.mp r
  have v := t.source.joint_partners.mpr (t.source.bounds_iff.mpr t)
  obtain ⟨p,b,c,k,m⟩ := partners_iff.mp v
  exact partners_iff.mpr ⟨p,b,c,k,fun x y z => (a x y z).trans (m x y z)⟩

#print axioms HeightPartner
#print axioms OrbitSource.height_volume
#print axioms OrbitSource.height_opposite
#print axioms OrbitSource.height_negative
#print axioms OrbitSource.height_partners
#print axioms OrbitSource.joint_partners
#print axioms joint_partners_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
