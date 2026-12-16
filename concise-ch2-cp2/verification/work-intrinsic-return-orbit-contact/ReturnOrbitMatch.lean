import ReturnFrameRegister


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- One comparison with u is used throughout. Move its second argument
to v. Among labels sharing a transverse direction with e, ask which z
matches v through a preimage of the first motion. -/
def oc_matches (Q : X → X → Prop) (e o u : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J v, sc_pair Q H J ∧ co_overlap Q D H ∧ J u v ∧
    ∀ z, (sx_next Q (sx_quiet Q e) z ∧ ∃ y, H y z ∧ Q y v) ↔ z=a

/-- Transporting v once more turns the preimage comparison into a
single column test, for any choice of names. -/
theorem oc_preimage (p : sc_pair Q H J) (vk : J v k) (z : X) :
    (∃ y, H y z ∧ Q y v) ↔ Q z k := by
  constructor
  · rintro ⟨y,yz,yv⟩
    exact (p.2.2 yz vk).mp yv
  obtain ⟨y,yz⟩ := p.1.2.1 z
  exact fun zk => ⟨y,yz,(p.2.2 yz vk).mpr zk⟩

/-- An isolated match forces the actual second image. This uses
neither an origin nor any coordinate construction. -/
theorem oc_target (eu : Q e u) (ra : Radial Q e a) (p : sc_pair Q H J)
    (uv : J u v)
    (matchAt : ∀ z, (sx_next Q (sx_quiet Q e) z ∧ ∃ y, H y z ∧ Q y v) ↔ z=a) :
    (∀ x y, H e x → H x y → y=a) ∧
    ∃ k, J v k ∧ sx_next Q (sx_quiet Q e) a ∧ Q a k ∧
      ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a := by
  obtain ⟨k,vk⟩ := p.2.1.1 v
  obtain ⟨sa,am⟩ := (matchAt a).mpr rfl
  have ak := (oc_preimage p vk _).mp am
  have pin := fun z s r => (matchAt z).mp ⟨s,(oc_preimage p vk _).mpr r⟩
  refine ⟨?_,k,vk,sa,ak,pin⟩
  intro x y ex xy
  have ey : Chain H H e y := ⟨x,ex,xy⟩
  have yk := (p.2.2 xy vk).mp ((p.2.2 ex uv).mp eu)
  have ay := ((sc_double p).1.2.2 ey a).mp
    (total_aligned_flip (show Aligned Q e a from ⟨_,ra,fun _ => Iff.rfl⟩))
  have row := ge_touch ay ak yk
  obtain ⟨b,nb,eb,ba⟩ := sa
  exact pin y ⟨b,nb,eb,fun t rt yt => ba t rt ((row t).mpr yt)⟩ yk

/-- All old trials can be recovered with the same angular layer at
every target and just two images of the chosen motion. -/
theorem oc_trials (eu : Q e u) (r : oc_matches Q e o u D) :
    co_trials Q e o D ∧
    ∀ a, Radial Q e a → a=o ∨ ∃ k, Q a k ∧
      ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=a := by
  constructor
  · intro a ra
    rcases r a ra with eq|⟨H,J,v,p,c,uv,h⟩
    · exact .inl eq
    obtain ⟨fix,k,_,sa,ak,pin⟩ := oc_target eu ra p uv h
    obtain ⟨x,ex⟩ := p.1.1 e
    obtain ⟨y,xy⟩ := p.1.1 x
    have xa : H x a := fix x y ex xy ▸ xy
    exact .inr ⟨H,J,sx_next Q (sx_quiet Q e),k,p,
      fun _ first next => next _ _ _ (first x ex) xa,sa,ak,pin,c⟩
  intro a ra
  rcases r a ra with eq|⟨H,J,v,p,_,uv,h⟩
  · exact .inl eq
  obtain ⟨_,k,_,_,ak,pin⟩ := oc_target eu ra p uv h
  exact .inr ⟨k,ak,pin⟩

#print axioms oc_matches
#print axioms oc_preimage
#print axioms oc_target
#print axioms oc_trials
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
