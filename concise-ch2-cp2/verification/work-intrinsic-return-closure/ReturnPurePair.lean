import ReturnCorDual
import ReturnPureClosure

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- The sum of two copies of the unit is live by anisotropy, before
    either signed comparison table has been defined. -/
theorem pure_distinct (p : Spine Q e f o)
    (r : Adjoint Q e f x y) (u : Times Q e f x y e) (s : Plus Q e f x y o) : x ≠ y := by
  intro eq
  obtain rfl := eq
  have re : Radial Q e e := .inl rfl
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,two⟩ := ops.sum_exists p.origin re re
  have live := norm_sum_live p (unit_square p) (unit_square p) p.unit two
  obtain ⟨_,tx⟩ := p.product two.1 r.radial
  have nx := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr u) p.unit).1
  have twice := p.right_dist two (p.unit_left r.radial) (p.unit_left r.radial) tx
  exact p.product_nonzero live nx tx ((ops.single p.origin s twice) ▸ p.origin)

theorem pure_phases (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    ∃ j, i≠j ∧ Plus Q e f i j o ∧ AxialPhase Q e f o j ∧
      ∀ k, AxialPhase Q e f o k → k=i ∨ k=j := by
  have p := s.1.spine
  obtain ⟨j,a,m,t⟩ := id ph
  refine ⟨j,pure_distinct p a m t,t,phase_reverse p a m t,?_⟩
  rintro k ⟨_,b,z,l⟩
  have d : SamePolynomial Q e f i k := ⟨_,_,_,_,a,b,m,z,t,l⟩
  exact (central_roots p (fun v => cx_ab s v) d).imp Eq.symm (fun h => adjoint_unique p h a)

theorem pure_axes (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (m : ge_match Q e f o R E F O T) :
    ∃ (A B : X → Y → Prop), cor_plane_axes Q e f o R E F O A ∧ cor_plane_axes Q e f o R E F O B ∧
      (∀ {x y}, T x y → A x y ∧ B x y) ∧
      (∃ i I J, AxialPhase Q e f o i ∧ AxialPhase R E F O I ∧ AxialPhase R E F O J ∧
        I ≠ J ∧ Plus R E F I J O ∧ A i I ∧ B i J ∧
        gp_grid Q e f R E F A i I ∧ gp_grid Q e f R E F B i J ∧ ¬ gp_grid Q e f R E F B i I) ∧
      ∀ W, cor_plane_axes Q e f o R E F O W →
        (∀ x y, W x y ↔ A x y) ∨ (∀ x y, W x y ↔ B x y) := by
  obtain ⟨i,ph⟩ := cx_phase h s
  obtain ⟨I,pk⟩ := cx_phase k t
  obtain ⟨J,ne,ij,pj,all⟩ := pure_phases t pk
  have a := cor_axes_lift h s k t ph pk m
  have b := cor_axes_lift h s k t ph pj m
  have ai := gp_lift_phase s t ph pk m
  have bj := gp_lift_phase s t ph pj m
  have ri := (cx_live s.1.spine ph).1
  have rk := (cx_live t.1.spine pk).1
  have rj := (cx_live t.1.spine pj).1
  refine ⟨_,_,a,b,fun x => ⟨gp_lift_includes s t ph pk m x,gp_lift_includes s t ph pj m x⟩,
    ⟨i,I,J,ph,pk,pj,ne,ij,ai,bj,(cor_axes_label h s k t a ri rk).mpr ai,
      (cor_axes_label h s k t b ri rj).mpr bj,
      fun bi => ne (cor_axes_single h s k t b ((cor_axes_label h s k t b ri rk).mp bi) bj)⟩,?_⟩
  intro W w
  obtain ⟨K,ik,phase⟩ := cor_axes_phase h s k t ph w
  rcases all K phase with eq|eq
  · exact .inl (cor_axes_oriented h s k t ph pk m w (eq ▸ ik))
  exact .inr (cor_axes_oriented h s k t ph pj m w (eq ▸ ik))

/-- Compare two charts on their generated parts. The two orientations are
    distinct even on generated points. Exhaustion is for lifts respecting
    the recovered arithmetic and adjoint, with the marks fixed. -/
theorem pure_pair (s : Start Q e f o) (r : cor_roots Q e f)
    (t : Start R E F O) (v : cor_roots R E F) :
    let A := idc_core Q e f o
    let B := idc_core R E F O
    let plane := fun (D : X → Y → Prop) (x : Subtype A) (y : Subtype B) =>
      gp_grid Q e f R E F D x.val y.val
    ∃ U V, cor_plane_axes Q e f o R E F O U ∧ cor_plane_axes Q e f o R E F O V ∧
      (∀ {x y}, cor_graph Q e f o R E F O x y → U x y ∧ V x y) ∧
      Bridge (idc_rel Q A) (idc_rel R B) (plane U) ∧
      Bridge (idc_rel Q A) (idc_rel R B) (plane V) ∧
      (∃ (i : Subtype A) (I J : Subtype B), AxialPhase Q e f o i.val ∧ AxialPhase R E F O I.val ∧
        AxialPhase R E F O J.val ∧ I ≠ J ∧ Plus R E F I.val J.val O ∧
        plane U i I ∧ plane V i J ∧ ¬ plane V i I) ∧
      ∀ W, cor_plane_axes Q e f o R E F O W →
        (∀ x y, plane W x y ↔ plane U x y) ∨ (∀ x y, plane W x y ↔ plane V x y) := by
  have h := pure_law s r
  have k := pure_law t v
  obtain ⟨U,V,u,w,shared,⟨i,I,J,pi,pI,pJ,ne,sum,_,_,a,b,n⟩,all⟩ :=
    pure_axes h s k t (cor_match r s v t)
  obtain ⟨left,right,_,_,d⟩ := cor_axes_graph h s k t u
  obtain ⟨_,other,_,_,g⟩ := cor_axes_graph h s k t w
  refine ⟨U,V,u,w,shared,d,g,⟨⟨i,(left i).mpr ⟨I,a⟩⟩,⟨I,(right I).mpr ⟨i,a⟩⟩,
    ⟨J,(other J).mpr ⟨i,b⟩⟩,pi,pI,pJ,fun eq => ne (congrArg Subtype.val eq),sum,a,b,n⟩,?_⟩
  have lift {M N : X → Y → Prop} (eq : ∀ a b, M a b ↔ N a b) (x : X) (y : Y) :
      gp_grid Q e f R E F M x y → gp_grid Q e f R E F N x y := by
    rintro ⟨a,b,c,d,l,k,m,n⟩
    exact ⟨a,b,c,d,l,k,(eq _ _).mp m,(eq _ _).mp n⟩
  intro W p
  rcases all W p with eq|eq
  · exact .inl (fun _ _ => ⟨lift eq _ _,lift (fun a b => (eq a b).symm) _ _⟩)
  exact .inr (fun _ _ => ⟨lift eq _ _,lift (fun a b => (eq a b).symm) _ _⟩)

#print axioms pure_distinct
#print axioms pure_phases
#print axioms pure_axes
#print axioms pure_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
