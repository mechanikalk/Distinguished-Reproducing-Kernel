import PositiveEntry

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
variable {e f o a b : X} {M N : X → X → Prop}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open Positive

theorem script_sign_linked_read (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a) :
    Radial (Links K) e a ∧ ¬ Origin (Links K) a ∧
    ∀ x y, M x y → ProjectiveScale (Links K) e a x y := by
  have p := r.spine
  have fixed := m.fixes p.origin p.pin
  exact ⟨p.parallel_axis m.parallel fixed (.inl rfl) ea,
    fun z => p.unit ((m.zero ea).mpr z),
    fun _ _ xy => Paired.move_scale p m.parallel fixed ea xy⟩

/-- Scaling includes exactly the representatives in each output row. -/
theorem script_sign_linked_rows (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a)
    (x y : X) : ProjectiveScale (Links K) e a x y ↔ SaturateRows (Links K) M x y := by
  have p := r.spine
  have read := (script_sign_linked_read r m ea).2.2
  constructor
  · intro xy
    obtain ⟨u,xu⟩ := m.1.1 x
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,_,au,av,gu⟩ := scaled_axes p gx (read x u xu)
    obtain ⟨_,_,bu,bv,gy⟩ := scaled_axes p gx xy
    obtain rfl := p.incidence.rays.single au bu
    obtain rfl := p.incidence.rays.single av bv
    exact ⟨u,xu,p.labels gu gy⟩
  rintro ⟨u,xu,row⟩
  obtain ⟨ra,D,w,d,da,dx,rw⟩ := read x u xu
  exact ⟨ra,D,w,d,da,dx,fun t => (rw t).trans (row t)⟩

theorem script_sign_linked_extend (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a) :
    LinkedPair K (ProjectiveScale (Links K) e a) N := by
  have read := (script_sign_linked_read r m ea).2.2
  have rows := script_sign_linked_rows r m ea
  refine ⟨⟨?_,?_,?_⟩,m.2.1,?_⟩
  · intro x
    obtain ⟨y,h⟩ := m.1.1 x
    exact ⟨y,read x y h⟩
  · intro y
    obtain ⟨x,h⟩ := m.1.2.1 y
    exact ⟨x,read x y h⟩
  · intro x y xy k
    obtain ⟨u,xu,row⟩ := (rows x y).mp xy
    refine (m.1.2.2 xu k).trans ?_
    constructor
    · rintro ⟨z,rz,h⟩
      exact ⟨z,rz,fun t => (h t).trans (row t)⟩
    rintro ⟨z,rz,h⟩
    exact ⟨z,rz,fun t => (h t).trans (row t).symm⟩
  intro x y u v xu yv z
  obtain ⟨w,xw,row⟩ := (rows x u).mp xu
  have vv : SameRow (Links K) v v := fun _ => Iff.rfl
  obtain ⟨left,right⟩ := m.2.2 xw yv z
  exact ⟨left.trans (r.rows.2.2 row vv z),right.trans (r.rows.2.2 vv row z)⟩

theorem script_sign_linked_both (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ea : M e a) (eb : N e b) :
    LinkedPair K (ProjectiveScale (Links K) e a) (ProjectiveScale (Links K) e b) :=
  (script_sign_linked_extend r (script_sign_linked_extend r m ea).swap eb).swap

theorem script_sign_linked_scale (r : ReturnsAt K e f o)
    (ra : Radial (Links K) e a) (na : ¬ Origin (Links K) a) :
    ∃ N, LinkedPair K (ProjectiveScale (Links K) e a) N := by
  have p := r.spine
  rcases (total_orbit r.datum p.unit).mp ((p.aligned_axis a).mpr ra) with eq|⟨_,N,m,ea⟩
  · exact (na (eq.symm ▸ p.origin)).elim
  exact ⟨N,script_sign_linked_extend r m ea⟩

#print axioms script_sign_linked_read
#print axioms script_sign_linked_rows
#print axioms script_sign_linked_extend
#print axioms script_sign_linked_both
#print axioms script_sign_linked_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
