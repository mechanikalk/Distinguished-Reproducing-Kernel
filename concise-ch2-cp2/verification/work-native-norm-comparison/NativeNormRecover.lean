import NativeNormResults

/-! The geometric return supplies all drawings before approximation. Coverage supplies finite tests. Uniqueness at one source forces tightness without a global limit premise. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

def RatioRecovery (Q : X → X → Prop) (e f o : X) :=
  UnitLaws Q e f o ∧ RatioOrder Q e f o ∧
  (∀ L, PencilMeasure Q e f o L → RatioArithmetic L ∧ RatioFrames L ∧
    (∀ n, DrawNorm L n → Located Q e n) ∧
    ∀ A, PencilMeasure Q e f o A →
      (∀ n, DrawNorm L n ↔ DrawNorm A n) ∧ (∀ x, DrawReal L x ↔ DrawReal A x) ∧
      (∀ x y, DrawBelow L x y ↔ DrawBelow A x y) ∧
      ∀ i x a b, DrawParts L i x a b ↔ DrawParts A i x a b) ∧
  (OneSource Q e → TightOrder Q e f)

theorem norm_recover (d : DualTests Q e f o) (twin : TwinRepresentative Q e f)
    (cov : Continuity.Cover Q e) : RatioRecovery Q e f o := by
  have m0 := twin_mobile d twin
  obtain ⟨_,gen⟩ := cover_generator m0 cov
  have turn := (generator_iff m0).mp gen
  have m := on_turn m0 turn
  have cover := (cover_iff m turn).mp cov
  have order := norm_order d m turn cover
  refine ⟨unit_laws d,order,?_,?_⟩
  · intro L v
    exact ⟨norm_arithmetic d v,norm_all_frames d v (still_source m0 gen),
      fun _ w => order.1 _ ((norm_draw d v _).mp w),fun _ => norm_stable_tables d v⟩
  rintro ⟨_,src,one⟩
  exact norm_tight_order d m turn cover (sight_separated m src.2.1 src.2.2 one)

theorem norm_joint (r : ReturnsAt K e f o) (a : Equivalent Q (Links K))
    (s : JointSymmetry K e f) (cov : Continuity.Cover Q e) :
    RatioOutput K ∧ RatioRecovery Q e f o := by
  have d := move_tests (links_tests r.datum) a.reverse
  have v : PencilMeasure Q e f o (Returned Q e f o) := .inl (fun _ _ _ => Iff.rfl)
  have twin := (sight_symmetry_twin d v ((orbit_external_symmetry r a).mp s)).1
  exact ⟨(datum_full r.datum).ratios,norm_recover d twin cov⟩

def RatioRealization (Q : X → X → Prop) (e f o : X) :=
  RatioRecovery Q e f o ∧ TightOrder Q e f ∧
  ∃ K, ReturnsAt K e f o ∧ Equivalent Q (Links K) ∧ RatioOutput K ∧
    OrbitMeasure K (Returned Q e f o) ∧ RatioArithmetic (Returned Q e f o) ∧
    Agree (Reconstruction (Returned Q e f o)) K

theorem norm_realization (r : ReturnsAt K e f o) (a : Equivalent Q (Links K))
    (s : JointSymmetry K e f) (cov : Continuity.Cover Q e) (one : OneSource Q e) :
    RatioRealization Q e f o := by
  obtain ⟨out,g⟩ := norm_joint r a s cov
  have v := orbit_external r a
  obtain ⟨arith,agree,_⟩ := out.2 _ ((datum_full r.datum).positive_graph.mpr v)
  exact ⟨g,g.2.2.2 one,K,r,a,out,v,arith,agree⟩

theorem norm_supported (sup : TotalSupport Q e f o) : RatioRealization Q e f o := by
  obtain ⟨⟨_,r,a,s⟩,cov,_,one⟩ := sup
  exact norm_realization r a s cov one

#print axioms RatioRecovery
#print axioms norm_recover
#print axioms norm_joint
#print axioms RatioRealization
#print axioms norm_realization
#print axioms norm_supported
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
