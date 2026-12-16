import ReturnScalarExtend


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

variable {W : X → Y → Prop}

theorem cx_phase_map (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_field Q e f R E F W) (ph : AxialPhase Q e f o i) (image : W i I) :
    AxialPhase R E F O I := by
  obtain ⟨j,adj,u,z⟩ := ph
  obtain ⟨J,h⟩ := m.1.2.1 j adj.1
  obtain ⟨a,b⟩ := cx_field_unit p q m
  exact ⟨J,(m.2 image h).mp adj,(m.1.2.2.2.2 image h a).mp u,(m.1.2.2.2.1 image h b).mp z⟩

/-- The image of i and the action on fixed scalars determine every entry. -/
theorem cx_rigid (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) (r : cx_field Q e f R E F W)
    (ext : ∀ {x y}, T x y → W x y) (image : W i I) (x : X) (y : Y) :
    W x y ↔ cx_lift Q e f i R E F I T x y := by
  have p := s.1.spine
  have q := t.1.spine
  have send {u v} (l : cx_lift Q e f i R E F I T u v) : W u v := by
    obtain ⟨a,b,c,d,h,k,fst,snd⟩ := l
    obtain ⟨x,ib,ax⟩ := h.value
    obtain ⟨y,id',cy⟩ := k.value
    obtain ⟨r',xr⟩ := r.1.2.1 x (product_axis ib)
    have eq := q.incidence.rays.single ((r.1.2.2.2.2 image (ext snd) xr).mp ib) id'
    subst r'
    obtain ⟨v',uv⟩ := r.1.2.1 u h.radial
    have out := q.incidence.single q.moves ((r.1.2.2.2.1 (ext fst) xr uv).mp ax) cy
    exact out ▸ uv
  refine ⟨?_,send⟩
  intro xy
  obtain ⟨v,xv⟩ := cx_build s t ph pk m (r.1.1 xy).1
  exact cx_field_single p q r (send xv) xy ▸ xv

theorem cx_phases (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    ∃ j, i≠j ∧ Plus Q e f i j o ∧ AxialPhase Q e f o j ∧
      ∀ k, AxialPhase Q e f o k → k=i ∨ k=j := by
  have p := s.1.spine
  obtain ⟨j,ne,ij,all⟩ := phase_pair p s.from_contact (cx_ab s) ph
  exact ⟨j,ne,ij,(phase_image_iff p s.from_contact).mp ((all j).mpr (.inr rfl)),
    fun _ k => (all _).mp ((phase_image_iff p s.from_contact).mpr k)⟩

/-- Fix a map of the self-adjoint scalars. There are exactly two
    extensions on scalars, distinguished by the image of any skew unit. -/
theorem cx_two (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    ∃ (J : Y) (A B : X → Y → Prop), I≠J ∧ Plus R E F I J O ∧
      cx_field Q e f R E F A ∧ cx_field Q e f R E F B ∧
      (∀ x y, T x y → A x y ∧ B x y) ∧ A i I ∧ B i J ∧ ¬ B i I ∧
      ∀ W, cx_field Q e f R E F W → (∀ x y, T x y → W x y) →
        (∀ x y, W x y ↔ A x y) ∨ (∀ x y, W x y ↔ B x y) := by
  obtain ⟨J,ne,sum,pj,all⟩ := cx_phases t pk
  have p := s.1.spine
  have q := t.1.spine
  have bj := cx_image_i p q ph pj m
  have b := cx_extend s t ph pj m
  refine ⟨J,_,_,ne,sum,cx_extend s t ph pk m,b,
    fun _ _ k => ⟨cx_includes p q ph pk m k,cx_includes p q ph pj m k⟩,
    cx_image_i p q ph pk m,bj,fun bi => ne (cx_field_single p q b bi bj),?_⟩
  intro W w ext
  obtain ⟨k,ik⟩ := w.1.2.1 i (cx_live p ph).1
  rcases all k (cx_phase_map p q w ph ik) with h|h
  · subst k
    exact .inl (cx_rigid s t ph pk m w (fun h => ext _ _ h) ik)
  subst k
  exact .inr (cx_rigid s t ph pj m w (fun h => ext _ _ h) ik)

#print axioms cx_phase_map
#print axioms cx_rigid
#print axioms cx_phases
#print axioms cx_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
