import StateSign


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "V" => (Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "eqc" => polar_code_eq
local notation "neg" => polar_code_neg

/-- Each phase, with its sign, can be read from a comparison of
    copies at the chosen anchor. The code is the forward output itself. -/
theorem st_phase (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) (I : Rc) :
    ordered_phase r.spine I ↔
    ∃ w s t, SameProbes (Links K) y y w y ∧ K w v s ∧ K v w t ∧ Links K s t ∧ I.val s := by
  constructor
  · intro ph
    obtain ⟨s,_,si,_⟩ := I.property
    obtain ⟨t,_,nt,_⟩ := (neg r.spine I).property
    obtain ⟨⟨a,b,ab,ba⟩,edge⟩ := (ordered_phase_read r si nt).mp ph
    obtain ⟨w,sw,_,reads⟩ := st_read r ny sv fresh a b
    exact ⟨w,s,t,sw,((reads s).1).mp ab,((reads t).2).mp ba,edge,si⟩
  rintro ⟨w,s,t,_,wv,vw,edge,si⟩
  have pair : Cycle.OrthogonalOutputs K s t := ⟨⟨w,v,wv,vw⟩,edge⟩
  have nt := (polar_code_neg_read r.spine si).mpr ((Cycle.output_iff r).mp pair).2.2
  exact (ordered_phase_read r si nt).mpr pair

/-- The same observed outputs work in both orders on this one line.
    They exhaust the phases and give opposite, distinct actions. -/
theorem st_both (r : ReturnsAt K e f o) (ny : ¬ Origin (Links K) y)
    (sv : SameProbes (Links K) y y v y) (fresh : ¬ SameRow (Links K) v y) :
    let p := r.spine
    st_turn K y v ↔
    ∃ w z s t, ∃ I : Rc, SameProbes (Links K) y y w y ∧ SameProbes (Links K) y y z y ∧
      K w v s ∧ K v w t ∧ K z v t ∧ K v z s ∧ Links K s t ∧
      I.val s ∧ (neg p I).val t ∧ s≠t ∧ ¬ SameRow (Links K) w z ∧
      (∀ J, ordered_phase p J ↔ J.val s ∨ J.val t) ∧
      ordered_products p (ordered_scale p I) ∧ ordered_products p (ordered_scale p (neg p I)) := by
  intro p
  constructor
  · rintro ⟨w,s,t,sw,wv,vw,edge⟩
    have pair : Cycle.OrthogonalOutputs K s t := ⟨⟨w,v,wv,vw⟩,edge⟩
    obtain ⟨adj,_,opp⟩ := (Cycle.output_iff r).mp pair
    let I := polar_code_of s adj.radial
    have si : I.val s := rfl
    have nt := (polar_code_neg_read p si).mpr opp
    have ph := (ordered_phase_read r si nt).mpr pair
    have diff := (Cycle.orientations r pair).1
    obtain ⟨z,sz,_,reads⟩ := st_read r ny sv fresh v w
    have zv := ((reads t).1).mp vw
    have vz := ((reads s).2).mp wv
    have split : ¬ SameRow (Links K) w z := fun row =>
      diff (datum_functional r.datum _ _ _ _ ((r.rows.2.2 row (fun _ => Iff.rfl) _).mp wv) zv)
    have prod (J : Rc) (h : ordered_phase p J) :=
      (ordered_products_iff r (ordered_scale p J)).mpr
        ⟨J,h,fun _ => (ordered_pair (Links K) e).refl _⟩
    refine ⟨w,z,s,t,I,sw,sz,wv,vw,zv,vz,edge,si,nt,diff,split,?_,prod I ph,
      prod _ (ordered_phase_neg r ph)⟩
    intro J
    obtain ⟨u,_,uj,_⟩ := J.property
    have m (B : Rc) (k : X) (hk : B.val k) : eqc J B ↔ J.val k := by
      refine ⟨fun eq => ?_,fun jk => ⟨_,jk,hk⟩⟩
      exact ((polar_code_iff uj hk).mp eq) ▸ uj
    exact ((ordered_phase_orientations r ph).2 J).trans (or_congr (m I s si) (m _ t nt))
  rintro ⟨w,z,s,t,_,sw,_,wv,vw,_,_,edge,_⟩
  exact ⟨w,s,t,sw,wv,vw,edge⟩

#print axioms st_phase
#print axioms st_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
