import FieldWitness

/- The earlier incidence phase test has an exact interpretation on the
   field planes. It detects a unitary square root of minus one. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial)
open NativeIncidenceDiagram.LocalBook.Profile (Bridge KernelEdges)
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar (Partners Datum)
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {F : Type} [Fld F]

theorem scalar_half : HalfTurn Q (pe : Pt F) (sm (-𝟙) pe) := by
  obtain ⟨D,b,t,db,edge⟩ := (model_contact (F:=F))
  obtain ⟨o,ho,doo⟩ := t.2.1
  rw [origin_iff'.mp ho] at doo
  obtain ⟨c,hc⟩ := par_scal t.1 doo
  have b1 : b.1 = -𝟙 := (h_pe b).symm.trans (Q_symm edge)
  have v := hc _ _ db
  rw [v] at b1
  change c * 𝟙 = -𝟙 at b1
  have ce : c = -𝟙 := (mul1 c).symm.trans b1
  rw [ce] at v
  exact ⟨D,t,v ▸ db⟩

theorem phase_coordinate {x : Pt F} :
    PhaseImage Q pe x ↔ ∃ c : F, x = sm c pe ∧ c*c = -𝟙 ∧ c† = -c := by
  have p := (model_tests F).1.geometry.spine
  constructor
  · rintro ⟨D,b,r,dx,y,dy,t⟩
    obtain ⟨c,hc⟩ := par_scal (phase_parallel p b r) (p.bridge_pin b)
    have xv := hc _ _ dx
    have yv := hc _ _ dy
    have sq := half_single p t scalar_half
    rw [yv,xv] at sq
    have v : c*(c*𝟙) = -𝟙*𝟙 := congrArg Prod.fst sq
    rw [mul1,mul1] at v
    have nc : c ≠ 𝟘 := by
      intro eq
      rw [eq,mul_zero] at v
      exact neg_one_ne_zero v.symm
    obtain ⟨z,dz⟩ := b.left (sm (-𝟙) pe)
    have hit : Q (pe : Pt F) (sm (-𝟙) pe) := by
      show h pe (sm (-𝟙) pe) = -𝟙
      fring [h,sm,pe]
    have hz : h x z = -𝟙 := (b.edge dx dz).mp hit
    rw [hc _ _ dz,xv,h_sm_left,h_sm_right,show h (pe : Pt F) (sm (-𝟙) pe) = -𝟙 from hit] at hz
    have norm : c*c† = 𝟙 := neg_inj (by
      have eq : -(c*c†) = c*(c† * -𝟙) := by fring
      exact eq.trans hz)
    refine ⟨c,xv,v,mul_cancel nc ?_⟩
    rw [norm,mul_neg,v,neg_neg]
  · rintro ⟨c,rfl,sq,bar⟩
    have nc : c ≠ 𝟘 := by
      intro eq
      rw [eq,mul_zero] at sq
      exact neg_one_ne_zero sq.symm
    have norm : c*c† = 𝟙 := by rw [bar,mul_neg,sq,neg_neg]
    have a := scale_parallel nc
    have b : Bridge Q Q (fun x y : Pt F => y = sm c x) := by
      refine ⟨a.total,a.onto,?_⟩
      intro x y u v xu yv
      unfold Q
      rw [xu,yv,h_sm_left,h_sm_right,← mulA,norm,one_mul]
    refine ⟨_,b,fun {_ _} z => z.symm ▸ radial_sm _ _,rfl,_,rfl,?_⟩
    have twice : sm c (sm c (pe : Pt F)) = sm (-𝟙) pe := by
      apply pair_eq
      · change c*(c*𝟙) = -𝟙*𝟙
        rw [← mulA,sq]
      · change c*(c*𝟘) = -𝟙*𝟘
        rw [mul_zero,mul_zero,mul_zero]
    rw [twice]
    exact scalar_half

theorem phase_test_iff (F : Type) [Fld F] :
    PhaseTests (Q : Pt F → Pt F → Prop) pe pf po ↔ ∃ c : F, c*c = -𝟙 ∧ c† = -c := by
  constructor
  · intro t
    obtain ⟨x,_,i,_⟩ := t.2.2
    obtain ⟨c,_,sq,bar⟩ := phase_coordinate.mp i
    exact ⟨c,sq,bar⟩
  · rintro ⟨c,sq,bar⟩
    have t := model_tests F
    have g := t.1.geometry
    have i : PhaseImage Q pe (sm c pe) := phase_coordinate.mpr ⟨c,rfl,sq,bar⟩
    exact phase_tests_iff.mpr ⟨t,_,phase_generator g.spine g.anchor
      ((phase_image_iff g.spine g.anchor).mp i)⟩

theorem ground_fails_phase : ¬ PhaseTests (Q : Pt Ground → Pt Ground → Prop) pe pf po := by
  intro h
  obtain ⟨c,sq,_⟩ := (phase_test_iff Ground).mp h
  exact no_imaginary c sq

theorem extension_passes_phase : PhaseTests (Q : Pt Extension → Pt Extension → Prop) pe pf po := by
  obtain ⟨c,sq,bar,_⟩ := imaginary
  exact (phase_test_iff Extension).mpr ⟨c,sq,bar⟩

theorem selected_phase :
    let I := (Q : Pt Extension → Pt Extension → Prop)
    PhaseDatum constructedTable pe pf po ∧ TwoPhases I pe ∧
    Partners constructedTable (Dual I pe false) pe pf po ∧
    PhaseSolution (RowQuadrance I pe pf po) constructedTable pe pf po ∧
    PhaseSolution (RowSpread I pe pf po) constructedTable pe pf po ∧
    (∀ K i j, Datum K pe i j → Equivalent I (KernelEdges K) → po=j ∧ Agree K constructedTable) := by
  have t := extension_passes_phase
  have eq := (tests_reconstruct (model_tests Extension)).both.1
  obtain ⟨_,p,q,s,_,u⟩ := phase_bootstrap t
  exact ⟨phase_datum_iff.mpr ⟨move_phase_tests t eq,fun x y z => eq.dual pe true x y z⟩,
    t.2.2,p,q,s,u⟩

#print axioms scalar_half
#print axioms phase_coordinate
#print axioms phase_test_iff
#print axioms ground_fails_phase
#print axioms extension_passes_phase
#print axioms selected_phase
end Concise.FieldModel
