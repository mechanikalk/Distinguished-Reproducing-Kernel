import CentreReadings

/- Unmarked selection by simultaneous exact comparison and a property
   of its centre. The two signed graphs are read on the same points. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

theorem roots_phase_datum (r : ReturnsAt K e f o) :
    CentreRoots K ↔ PhaseDatum K e f o := by
  have l := datum_links r.datum
  refine (centre_roots_iff r.source).trans (Iff.trans ?_ phase_datum_iff.symm)
  exact ⟨fun k => ⟨move_phase_tests k l,(dual_tests_datum.mp r.datum).2⟩,
    fun h => move_phase_tests h.1 l.reverse⟩

theorem whole_phase_iff :
    WholeComparison K ∧ CentreRoots K ↔ ∃ e f o, PhaseDatum K e f o := by
  constructor
  · rintro ⟨w,c⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨_,_,_,(roots_phase_datum r).mp c⟩
  rintro ⟨_,_,_,d⟩
  exact ⟨datum_full d.1,(roots_phase_datum (datum_returns_at d.1)).mpr d⟩

/-- The scalar phase is unnecessary for the dimension and the signed kernels. -/
theorem signed_rank (w : WholeComparison K) :
    let P := Links K
    ∃ e f o, ReturnsAt K e f o ∧ IntrinsicChart K e f o ∧
      (∀ a b k, ReturnsAt K a b k → k=o ∧ a=e) ∧
      (∀ c, (∀ x y z, K x y z → ∃ w, Times P e f c z w ∧ K x y w) ↔ c=e) ∧
      RaySpread P e e f e ∧ (∀ x, ¬ Origin P x → ∃ y, RaySpread P e x y e) ∧
      (¬ ∃ x y z, RaySpread P e x y e ∧ RaySpread P e x z e ∧ RaySpread P e y z e) ∧
      Partners K (HeightPartner K) e f o ∧
      (∀ L, Partners K L e f o ↔ Agree L (HeightPartner K)) ∧
      (∀ x, ∃ a b, Grid P e f a b x) ∧
      (∀ a b, Radial P e a → Radial P e b → ∃ x, Grid P e f a b x) ∧
      ∀ x y a b c d, Grid P e f a b x → Grid P e f c d y →
        (SameRow P x y ↔ a=c ∧ b=d) ∧ ∀ z,
        (K x y z ↔ ∃ c' d' u v t s w,
          Adjoint P e f c c' ∧ Adjoint P e f d d' ∧
          Times P e f a c' u ∧ Times P e f b d' v ∧ Plus P e f u v t ∧
          Plus P e f e t s ∧ Times P e f s s w ∧ Times P e f w s z) ∧
        (HeightPartner K x y z ↔ ∃ c' d' u v t s w q,
          Adjoint P e f c c' ∧ Adjoint P e f d d' ∧
          Times P e f a c' u ∧ Times P e f b d' v ∧ Plus P e f u v t ∧
          Plus P e f t s e ∧ Times P e f s s w ∧ Times P e f w s q ∧
          ((Origin P q ∧ Origin P z) ∨ Times P e f q z e)) := by
  obtain ⟨_,e,f,o,r,_,fixed,scale⟩ := w.exact_geometry
  have s := r.source
  have b := s.bounds_iff.mpr r
  obtain ⟨ef,perp,no⟩ := spread_rank r.spine
  obtain ⟨cover,make,ids,_⟩ := s.two_coordinates
  exact ⟨e,f,o,r,s.intrinsic_chart,fixed,scale,ef,perp,no,s.joint_partners.mpr b,
    fun _ => ⟨fun h => (joint_partners_iff.mp h).2.2.2,
      fun h => joint_partners_iff.mpr ⟨s,b.1,b.2,h⟩⟩,cover,make,
    fun _ _ _ _ _ _ gx gy => ⟨ids _ _ _ _ _ _ gx gy,
      fun z => ⟨compact_cells r gx gy z,partner_cells s gx gy z⟩⟩⟩

/-- No carrier, scalar operation, phase, dimension, or model supplied to
    the selection test. The conclusion is algebraic and up to equal rows. -/
theorem direct_selection (K : X → X → X → Prop) :
    WholeComparison K ∧ CentreRoots K ↔
    let P := Links K
    ∃ e f o i j,
      ReturnsAt K e f o ∧ IntrinsicChart K e f o ∧
      Partners K (HeightPartner K) e f o ∧
      (∀ c, (∀ x y z, K x y z → ∃ w, Times P e f c z w ∧ K x y w) ↔ c=e) ∧
      RaySpread P e e f e ∧
      (¬ ∃ x y z, RaySpread P e x y e ∧ RaySpread P e x z e ∧ RaySpread P e y z e) ∧
      i ≠ j ∧ Adjoint P e f i j ∧ HalfTurn P i j ∧
      (∀ t, CoordinateRecovery P e f o t ↔ t=i ∨ t=j) ∧
      (∀ A, RowGraph P e f o A → ∀ t, TablePhase A t ↔ t=i ∨ t=j) ∧
      (∀ x, ∃ a b c d, FourReadings P e f i x a b c d) ∧
      (∀ a b c d, (∃ x, FourReadings P e f i x a b c d) ↔
        Adjoint P e f a a ∧ Adjoint P e f b b ∧ Adjoint P e f c c ∧ Adjoint P e f d d) ∧
      (∀ x y a b c d a' b' c' d', FourReadings P e f i x a b c d →
        FourReadings P e f i y a' b' c' d' → (SameRow P x y ↔ a=a' ∧ b=b' ∧ c=c' ∧ d=d')) ∧
      (∀ A, RowGraph P e f o A → ∀ x y a b, Adjoint P e f x y →
        (TableCoordinates A i x a b ↔ TableCoordinates A j y a b)) ∧
      VerifiedBit K (WholeComparison K ∧ CentreRoots K) ∧
      VerifiedBit K (CoordinateRecovery P e f o i) := by
  constructor
  · rintro ⟨w,c⟩
    obtain ⟨e,f,o,r,chart,_,scale,ef,_,no,dual,_⟩ := signed_rank w
    have s := r.source
    obtain ⟨i,j,_,_,ne,adj,opp,_,_,_,_,_,_,_,_,all,table,rev⟩ := central_pair s c
    have a := (all i).mpr (.inl rfl)
    obtain ⟨read,build⟩ := four_readings_domain a
    exact ⟨e,f,o,i,j,r,chart,dual,scale,ef,no,ne,adj,opp,all,table,read,build,
      fun _ _ _ _ _ _ _ _ _ _ => four_readings_rows a,rev,
      (s.verified _).mpr ⟨w,c⟩,(s.verified _).mpr a⟩
  rintro ⟨e,f,o,i,_,r,_,_,_,_,_,_,_,_,all,_⟩
  exact ⟨datum_full r.datum,(centre_roots_iff r.source).mpr ((all i).mpr (.inl rfl)).phase⟩

#print axioms roots_phase_datum
#print axioms whole_phase_iff
#print axioms signed_rank
#print axioms direct_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
