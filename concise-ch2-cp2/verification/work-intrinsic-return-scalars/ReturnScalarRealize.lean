import ReturnScalarOrientation
import ReturnScalarPlane
import ReturnScalarFrame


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

/-- Any map of the fixed scalars occurs as the actual restriction
    of an incidence correspondence. Either skew unit may be chosen. -/
theorem cx_realize (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    ∃ G, Bridge Q R G ∧ G e E ∧ G i I ∧
      ∀ x y, T x y ↔ Adjoint Q e f x x ∧ G x y := by
  have p := s.1.spine
  have q := t.1.spine
  have l := cx_extend s t ph pk m
  obtain ⟨G,d,ee,r⟩ := cx_plane_realize s t l
  refine ⟨G,d,ee,((r i I).mp (cx_image_i p q ph pk m)).2,?_⟩
  intro x y
  constructor
  · intro a
    exact ⟨(m.1 a).1,((r x y).mp (cx_includes p q ph pk m a)).2⟩
  rintro ⟨ax,g⟩
  obtain ⟨z,xz⟩ := m.2.1 x ax
  have eq := cx_field_single p q l (cx_includes p q ph pk m xz) ((r x y).mpr ⟨ax.1,g⟩)
  exact eq ▸ xz

theorem cx_scalar_iff (s : Start Q e f o) (t : Start R E F O)
    (a : rf_law Q e o) (b : rf_law R E O) :
    (∃ T, Bridge Q R T) ↔ ∃ W, cx_fixed Q e f R E F W := by
  constructor
  · rintro ⟨D,d⟩
    obtain ⟨_,_,w,ee,_⟩ := tn_align (tn_direct a) (tn_direct b) d
    obtain ⟨_,r⟩ := cx_field_of s t w ee
    exact cx_restrict r
  rintro ⟨W,m⟩
  obtain ⟨_,ph⟩ := cx_phase a s
  obtain ⟨_,pk⟩ := cx_phase b t
  obtain ⟨G,g,_⟩ := cx_realize s t ph pk m
  exact ⟨G,g⟩

theorem cx_chain {Z : Type} {P : Z → Z → Prop} {W : Y → Z → Prop}
    (a : Bridge Q R T) (b : Bridge R P W) :
    Bridge Q P (fun x z => ∃ y, T x y ∧ W y z) := by
  constructor
  · intro x
    obtain ⟨y,h⟩ := a.left x
    obtain ⟨z,k⟩ := b.left y
    exact ⟨z,y,h,k⟩
  · intro z
    obtain ⟨y,h⟩ := b.right z
    obtain ⟨x,k⟩ := a.right y
    exact ⟨x,y,k,h⟩
  rintro _ _ _ _ ⟨_,i,j⟩ ⟨_,l,m⟩
  exact (a.edge i l).trans (b.edge j m)

variable {Z Z' : Type} {P : Z → Z → Prop} {P' : Z' → Z' → Prop}
variable {a₁ b₁ c₁ : Z} {a₂ b₂ c₂ : Z'} {C D' : Y → Y → Y → Prop}

theorem cx_frames (u : cx_frame K e P a₁ b₁ c₁) (v : cx_frame C E P' a₂ b₂ c₂) :
    (∃ G, Bridge (Links K) (Links C) G) ↔ ∃ T, cx_fixed P a₁ b₁ P' a₂ b₂ T := by
  obtain ⟨a,s,_,d,_⟩ := u
  obtain ⟨b,t,_,r,_⟩ := v
  refine Iff.trans ?_ (cx_scalar_iff s t a b)
  exact ⟨fun ⟨_,g⟩ => ⟨_,cx_chain (cx_chain d.flip g) r⟩,
    fun ⟨_,g⟩ => ⟨_,cx_chain (cx_chain d g) r.flip⟩⟩

#print axioms cx_realize
#print axioms cx_scalar_iff
#print axioms cx_chain
#print axioms cx_frames
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
