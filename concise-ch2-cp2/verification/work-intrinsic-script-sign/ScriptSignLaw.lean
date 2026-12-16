import ScriptSignHistory

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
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
open NativeIncidencePlane (Power)


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

theorem script_sign_law (law : Repeat.Law K e f o) :
    script_sign_history K ∧ VerifiedBit K (script_sign_history K) ∧
    Range.Early K (script_sign_history K) ∧
    VerifiedBit K (positive_four K e f o ∧ positive_expand K e) := by
  have r := ((Repeat.criterion K).mp law).1
  have joint := script_sign_joint law
  have history := (script_sign_history_iff r).mpr joint
  exact ⟨history,(r.source.verified _).mpr history,(Range.early_iff r _).mpr history,
    (r.source.verified _).mpr ((positive_expand_joint r).mp joint)⟩

theorem script_sign_record (r : ReturnsAt K e f o) :
    Range.Early K (VerifiedBit K (script_sign_history K)) ↔
      ∀ a, Radial (Links K) e a → ∃ b, Times (Links K) e f b b a :=
  (Range.early_iff r _).trans ((r.source.verified _).trans
    ((script_sign_history_iff r).trans (script_sign_squares_iff r)))

/-- A correspondence of whole tables can change the carrier.
    The ternary relation transports the labels as well as the inputs. -/
theorem script_sign_forward {Y : Type} {L : Y → Y → Y → Prop} {G : X → Y → Prop}
    (r : ReturnsAt K e f o) (left : ∀ x, ∃ a, G x a) (right : ∀ a, ∃ x, G x a)
    (c : ∀ {x y z a b d}, G x a → G y b → G z d → (K x y z ↔ L a b d))
    (joint : positive_joint K) : positive_joint L := by
  obtain ⟨⟨x,y,u,v,xy,yx,ne⟩,b,t,row,step⟩ := joint
  obtain ⟨X',gx⟩ := left x
  obtain ⟨Y',gy⟩ := left y
  obtain ⟨U',gu⟩ := left u
  obtain ⟨V',gv⟩ := left v
  obtain ⟨B',gb⟩ := left b
  obtain ⟨T',gt⟩ := left t
  have hit := (c gx gy gu).mp xy
  refine ⟨⟨_,_,_,_,hit,(c gy gx gv).mp yx,?_⟩,B',T',?_,?_⟩
  · intro eq
    exact ne (datum_functional r.datum _ _ _ _ xy ((c gx gy gv).mpr (eq ▸ hit)))
  · intro a
    obtain ⟨z,gz⟩ := right a
    exact (c gb gz gt).mp (row z)
  intro a d h
  obtain ⟨i,gi⟩ := right a
  obtain ⟨j,gj⟩ := right d
  obtain ⟨k,l,m,kk,ll,jt⟩ := step i j ((c gi gi gj).mpr h)
  obtain ⟨_,gk⟩ := left k
  obtain ⟨_,gl⟩ := left l
  obtain ⟨_,gm⟩ := left m
  exact ⟨_,_,_,(c gk gk gl).mp kk,(c gl gl gm).mp ll,(c gj gt gm).mp jt⟩

theorem script_sign_invariant {Y : Type} {L : Y → Y → Y → Prop} {G : X → Y → Prop}
    {e' f' o' : Y} (r : ReturnsAt K e f o) (s : ReturnsAt L e' f' o')
    (left : ∀ x, ∃ a, G x a) (right : ∀ a, ∃ x, G x a)
    (c : ∀ {x y z a b d}, G x a → G y b → G z d → (K x y z ↔ L a b d)) :
    script_sign_history K ↔ script_sign_history L :=
  (script_sign_history_iff r).trans (Iff.trans
    ⟨script_sign_forward r left right c,
      script_sign_forward (G:=fun a x => G x a) s right left (fun gx gy gz => (c gx gy gz).symm)⟩
    (script_sign_history_iff s).symm)

theorem script_sign_classify (r : ReturnsAt K e f o) :
    script_sign_history K ↔ ordered_cycle K ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w :=
  (script_sign_history_iff r).trans (positive_cycle_iff r)

theorem script_sign_basis (r : ReturnsAt K e f o) :
    script_sign_history K ↔
      (∃ x, ordered_grows K x) ∧ UnitCoverage (Links K) :=
  (script_sign_history_iff r).trans (positive_coverage_iff r)

/-- The pure symmetry test is independent of the chosen admissible
    marking. On each such marking it supplies the same pair of
    product laws, together with both projective measurements. -/
theorem script_sign_reproduction (history : script_sign_history K)
    (r : ReturnsAt K e f o) :
    let p := r.spine
    let Q := Links K
    let E := polar_code_one Q e
    let R := polar_code_carrier (Links K) e
    ∃ a, ordered_phase p a ∧
      let T := ordered_geometry_action p a
      let d := ordered_scale p a
      ordered_products p d ∧ CentralMotion K T ∧ SquaresTo K T (HalfTurn Q) ∧
      (∀ sign, Transport (Dual Q e sign) T ∧ Transport (Projective.quadrance Q e sign) T ∧
        Transport (Projective.spread Q e sign) T) ∧
      ∀ (vs : List (R × R)) (x : R × R × R),
        ordered_eq3 (vs.foldr (fun v => ordered_compact p (d v)) x)
          (ordered_act p (vs.foldr (fun _ => polar_code_mul p a) E)
            (vs.foldr (ordered_boost p) x)) := by
  have joint := (script_sign_history_iff r).mp history
  exact (ordered_reproduction r).mp (positive_phase r joint)

#print axioms script_sign_law
#print axioms script_sign_record
#print axioms script_sign_forward
#print axioms script_sign_invariant
#print axioms script_sign_classify
#print axioms script_sign_basis
#print axioms script_sign_reproduction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
