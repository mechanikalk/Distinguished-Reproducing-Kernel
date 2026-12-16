import FrameNativeTest

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- The old diagonal need never be postulated. Even when all
    radial images are admitted at the other two vertices, one
    simultaneous update gives exactly the final relation. The
    result is the greatest fixed relation, possibly empty. -/
theorem signed_simultaneous_fixed (law : ReturnsAt K e f o) :
    let R := Radial (fun a b => K a b o)
    let L := Dual (Links K) e false
    let C := fun x u => x ≠ o ∧ u ≠ o ∧ R x u ∧ ∃ a b, K u x a ∧ L u x b ∧ L a b o
    let step := fun (M : X → X → Prop) x u => C x u ∧
      ∀ y z, K x y o → K x z o →
        ∃ v w, M y v ∧ M z w ∧ K u v o ∧ K u w o ∧ (K y z o → K v w o)
    let S := fun x u => C x u ∧ ∃ d, K x x d ∧ K u u d
    (∀ x u, step R x u ↔ S x u) ∧
    (∀ x u, step C x u ↔ S x u) ∧
    (∀ x u, step S x u ↔ S x u) ∧
    (∀ x u, (∃ M, (∀ y v, M y v → step M y v) ∧ M x u) ↔ S x u) ∧
    (∀ x, x ≠ o → ((∃ u, S x u) ↔ CentreRoots K)) := by
  intro R L C step S
  obtain ⟨p,anc,_⟩ := geometry law
  have up {A B : X → X → Prop} (sub : ∀ x u, A x u → B x u)
      {x u} (h : step A x u) : step B x u := by
    refine ⟨h.1,?_⟩
    intro y z xy xz
    obtain ⟨v,w,m,n,rest⟩ := h.2 y z xy xz
    exact ⟨v,w,sub y v m,sub z w n,rest⟩
  have largest {x u} (h : step R x u) : S x u := by
    obtain ⟨nx,_,xu,a,b,pos,neg,hit⟩ := h.1
    have live : ¬ Origin (Links K) x := fun z => nx (p.pin z)
    obtain ⟨y,z,xyl,xzl,yzl⟩ := signed_old_triangle p anc live
    have xy := (compact_link law).mpr xyl
    have xz := (compact_link law).mpr xzl
    have yz := (compact_link law).mpr yzl
    obtain ⟨v,w,yv,zw,uv,uw,keep⟩ := h.2 y z xy xz
    obtain ⟨_,ph,sx⟩ := (signed_one_triangle law xy xz yz xu pos neg hit).mp
      ⟨v,w,yv,zw,uv,uw,keep yz⟩
    exact signed_phase_read law live ph sx
  have inside {x u} (h : S x u) : ∃ i, PhaseImage (Links K) e i ∧
      ProjectiveScale (Links K) e i x u := by
    obtain ⟨⟨nx,_,xu,a,b,pos,neg,hit⟩,d,old,kept⟩ := h
    have live : ¬ Origin (Links K) x := fun z => nx (p.pin z)
    exact (signed_cell_iff law live).mp
      ⟨xu.resolve_left (signed_different law live pos neg hit),a,b,d,pos,neg,hit,old,kept⟩
  have forward (x u : X) (h : S x u) : step S x u := by
    obtain ⟨_,ph,sx⟩ := inside h
    obtain ⟨total,move,_⟩ := (Cycle.phase_operator_iff law).mp ph
    refine ⟨h.1,?_⟩
    intro y z xy xz
    obtain ⟨v,sy⟩ := total y
    obtain ⟨w,sz⟩ := total z
    have ny : ¬ Origin (Links K) y := fun hy => hy x (p.symmetric ((compact_link law).mp xy))
    have nz : ¬ Origin (Links K) z := fun hz => hz x (p.symmetric ((compact_link law).mp xz))
    exact ⟨v,w,signed_phase_read law ny ph sy,signed_phase_read law nz ph sz,
      (move _ _ _ _ _ sx sy).mp xy,(move _ _ _ _ _ sx sz).mp xz,(move _ _ _ _ _ sy sz).mp⟩
  have cr : ∀ x u, C x u → R x u := fun _ _ h => h.2.2.1
  have sc : ∀ x u, S x u → C x u := fun _ _ h => h.1
  refine ⟨fun x u => ⟨largest,fun h => up cr (up sc (forward x u h))⟩,
    fun x u => ⟨fun h => largest (up cr h),fun h => up sc (forward x u h)⟩,
    fun x u => ⟨fun h => largest (up cr (up sc h)),forward x u⟩,?_,?_⟩
  · intro x u
    constructor
    · rintro ⟨M,carry,m⟩
      exact largest (up (A:=M) (fun y v g => cr _ _ (carry y v g).1) (carry x u m))
    exact fun h => ⟨S,forward,h⟩
  intro x nx
  refine Iff.trans ?_ (Cycle.roots law)
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨i,ph,_⟩ := inside h
    exact ⟨i,(Cycle.phase_iff law).mpr ph⟩
  rintro ⟨i,j,t⟩
  have ph := (Cycle.phase_iff law).mp ⟨j,t⟩
  obtain ⟨u,sx⟩ := ((Cycle.phase_operator_iff law).mp ph).1 x
  exact ⟨u,signed_phase_read law (fun z => nx (p.pin z)) ph sx⟩

#print axioms signed_simultaneous_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
