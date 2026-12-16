import FieldPhase
import FieldBridge

/- The two scalar orientations occur in the existing quadrance and spread
   tests. Keep the larger analytic family search separate from this proof. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Radial Grid)
open NativeIncidenceDiagram.LocalBook.Profile (Bridge)
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar (Partners)
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-- On the field planes the two readings classify points themselves. -/
theorem coordinates (F : Type) [Fld F] :
    let R := Links (Dual (Q : Pt F → Pt F → Prop) pe true)
    (∀ x, ∃ a b, Grid R pe pf a b x) ∧
    (∀ a b, Radial R pe a → Radial R pe b → ∃ x, Grid R pe pf a b x) ∧
    (∀ a b c d x y, Grid R pe pf a b x → Grid R pe pf c d y → (x=y ↔ a=c ∧ b=d)) := by
  obtain ⟨r,eq⟩ := model_return F
  obtain ⟨cover,make,read,_⟩ := r.source.two_coordinates
  refine ⟨cover,make,?_⟩
  intro a b c d x y gx gy
  have k := read _ _ _ _ _ _ gx gy
  constructor
  · rintro rfl
    exact k.mp fun _ => Iff.rfl
  · intro same
    exact row_inj (fun z => (eq x z).trans ((k.mpr same z).trans (eq y z).symm))

theorem orientation_reading {A : Pt Extension → Pt Extension → Pt Extension → Prop}
    (graph : RowGraph Q pe pf po A) (x : Pt Extension) :
    let i := Cplx.i Ground
    TablePhase A x ↔ x = sm i pe ∨ x = sm (-i) pe := by
  intro i
  have sq : i*i = -𝟙 := Cplx.i_sq fixed
  have bar : i† = -i := Cplx.i_conj fixed
  have t := extension_passes_phase
  have axis := (phase_bootstrap t).2.2.2.2.1 A graph
  apply (axis.1.turn x).trans
  constructor
  · intro hx
    obtain ⟨c,rfl,cc,_⟩ := phase_coordinate.mp hx
    rcases Fld.dec (c + -i) 𝟘 with h|h
    · exact .inl (congrArg (fun u => sm u pe) (sub_eq h))
    · have k : (c + -i)*(c+i) = c*c + -(i*i) := by fring
      rw [cc,sq,addN] at k
      have n := mul_cancel h (k.trans (mul_zero _).symm)
      exact .inr (congrArg (fun u => sm u pe) (neg_unique ((addC i c).trans n)))
  · rintro (rfl|rfl)
    · exact phase_coordinate.mpr ⟨i,rfl,sq,bar⟩
    · exact phase_coordinate.mpr ⟨-i,rfl,by rw [neg_mul,mul_neg,neg_neg,sq],by rw [cjN,bar]⟩

/-- One and the same table passes the earlier phase tests and the joint return.
    The two measured graphs identify the same pair of points. -/
theorem selected_source :
    let I := (Q : Pt Extension → Pt Extension → Prop)
    let K := constructedTable
    let i := Cplx.i Ground
    let A := RowQuadrance I pe pf po
    let B := RowSpread I pe pf po
    OrbitSource K pe pf po ∧ IntrinsicChart K pe pf po ∧ PointLogic K ∧
    WholeComparison K ∧ WithinHeight K ∧ FillsHeight K ∧
    PhaseDatum K pe pf po ∧ TwoPhases I pe ∧ Partners K (Dual I pe false) pe pf po ∧
    PhaseSolution A K pe pf po ∧ PhaseSolution B K pe pf po ∧
    sm i pe ≠ sm (-i) pe ∧
    (∀ x, (TablePhase A x ↔ x = sm i pe ∨ x = sm (-i) pe) ∧
      (TablePhase B x ↔ x = sm i pe ∨ x = sm (-i) pe)) ∧
    VerifiedBit K (PhaseTests I pe pf po) ∧ VerifiedBit K (PhaseDatum K pe pf po) := by
  have r := (model_return Extension).1
  have s := r.source
  have b := s.bounds_iff.mpr r
  obtain ⟨d,p,partners,q,v,_⟩ := selected_phase
  refine ⟨s,s.intrinsic_chart,s.point_logic,constructed_whole,b.1,b.2,d,p,partners,q,v,
    ?_,fun x => ⟨orientation_reading (.inl (fun _ _ _ => Iff.rfl)) x,
    orientation_reading (.inr (fun _ _ _ => Iff.rfl)) x⟩,
    verify_proof _ extension_passes_phase,verify_proof _ d⟩
  intro h
  have e : Cplx.i Ground * 𝟙 = -(Cplx.i Ground) * 𝟙 := congrArg Prod.fst h
  rw [mul1,mul1] at e
  exact Cplx.i_conj_ne fixed ((Cplx.i_conj fixed).trans e.symm)

theorem distinct_returns :
    let R := Dual (Q : Pt Ground → Pt Ground → Prop) pe true
    WholeComparison constructedTable ∧ WholeComparison R ∧
      (∀ G, ¬ Bridge (Links constructedTable) (Links R) G) ∧
      PhaseTests (Q : Pt Extension → Pt Extension → Prop) pe pf po ∧
      ¬ PhaseTests (Q : Pt Ground → Pt Ground → Prop) pe pf po :=
  ⟨constructed_whole,model_whole Ground,no_links_bridge,extension_passes_phase,ground_fails_phase⟩

#print axioms coordinates
#print axioms orientation_reading
#print axioms selected_source
#print axioms distinct_returns
end Concise.FieldModel
