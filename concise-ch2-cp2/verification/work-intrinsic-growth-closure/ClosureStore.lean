import ClosureAllocate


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

variable {S T : X → Prop}

def cl_emits (K : X → X → X → Prop) (S : X → Prop) (z : X) :=
  ∃ a b, S a ∧ S b ∧ K a b z

theorem cl_finite (r : ReturnsAt K e f o) (fs : Batch S) :
    Batch (cl_emits K S) := by
  have ft := script_sign_image (cl_pairs fs fs) (fun p z => K p.1 p.2 z)
    (fun _ _ => Escape.table_value r _ _) (fun _ _ _ _ => datum_functional r.datum _ _ _ _)
  apply Release.reindex ft
  intro z
  exact ⟨fun ⟨a,b,sa,sb,h⟩ => ⟨(a,b),⟨sa,sb⟩,h⟩,fun ⟨p,sm,h⟩ => ⟨_,_,sm.1,sm.2,h⟩⟩

theorem cl_copy (r : ReturnsAt K e f o) (same : SameProbes (Links K) x y u v) (z : X) :
    (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z) := by
  have fwd := dual_probes r.spine true (geometry r).2.2.2 x y u v same
  obtain ⟨a,xy⟩ := Escape.table_value r x y
  obtain ⟨b,yx⟩ := Escape.table_value r y x
  obtain ⟨c,vu⟩ := Escape.table_value r v u
  obtain rfl := adjoint_unique r.spine (Cycle.flip r xy yx) (Cycle.flip r ((fwd a).mp xy) vu)
  exact ⟨fwd z,fun h => (datum_functional r.datum _ _ _ _ yx h) ▸ vu,
    fun h => (datum_functional r.datum _ _ _ _ vu h) ▸ yx⟩

/-- One relation assigns exactly one new row to each ordered pair of
    old emissions. The comparison of the new outputs recovers both
    old orders, as well as all probes. -/
def cl_store (K : X → X → X → Prop) (S T : X → Prop) (y : X) :=
  ∃ F : X × X → X → Prop,
    (∀ u v, cl_emits K S u → cl_emits K S v → ∃ x, F (u,v) x) ∧
    (∀ i x z, F i x → F i z → x=z) ∧
    (∀ i j x z, F i x → F j z → SameRow (Links K) x z → i=j) ∧
    ∀ i x, F i x → cl_emits K S i.1 ∧ cl_emits K S i.2 ∧ T x ∧
      (∀ w, Growth.Step K S w → ¬ SameRow (Links K) x w) ∧
      ∃ s t, T s ∧ T t ∧ K x y s ∧ K y x t ∧ SameProbes (Links K) i.1 i.2 s t ∧
        ∀ z, (K i.1 i.2 z ↔ K s t z) ∧ (K i.2 i.1 z ↔ K t s z)

theorem cl_build (r : ReturnsAt K e f o) (full : cl_full K) (fs : Batch S)
    (hy : Growth.Step K S y) (ny : ¬ Origin (Links K) y) :
    ∃ T : X → Prop, Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧ cl_store K S T y := by
  let U := cl_emits K S
  have fu := cl_finite r fs
  have rad (x : X) (ux : U x) : Radial (Links K) e x := by
    obtain ⟨_,_,_,_,g⟩ := ux
    exact lg_radial r.2 g
  let V := fun i : X × X => U i.1 ∧ U i.2
  have split (i j : X × X) (vi : V i) (vj : V j) : i=j ∨ i≠j := by
    rcases axis_split r.spine (rad _ vi.1) (rad _ vj.1) with l|l
    · rcases axis_split r.spine (rad _ vi.2) (rad _ vj.2) with h|h
      · exact .inl (Prod.ext l h)
      exact .inr (fun eq => h (congrArg Prod.snd eq))
    exact .inr (fun eq => l (congrArg Prod.fst eq))
  let R := fun (i : X × X) (x : X) => ∃ s t,
    K x y s ∧ K y x t ∧ SameProbes (Links K) i.1 i.2 s t
  have supply (i : X × X) (vi : V i) (T : X → Prop) (ft : Batch T) :
      ∃ x, R i x ∧ ∀ t, T t → ¬ SameRow (Links K) x t := by
    obtain ⟨a,b,_,_,l⟩ := vi.1
    obtain ⟨c,d,_,_,m⟩ := vi.2
    obtain ⟨x,s,t,xy,yx,same,fresh⟩ := cl_close r full ny l m ft
    exact ⟨x,⟨s,t,xy,yx,same⟩,fresh⟩
  obtain ⟨B,fb,sub,F,get,one,read,pin⟩ :=
    cl_allocate (cl_pairs fu fu) (Release.finite_next r fs) split R supply
  have by' := sub _ hy
  refine ⟨_,Release.finite_next r fb,fun x hx => .inl (sub x hx),F,
    fun u v a b => get (u,v) ⟨a,b⟩,one,pin,?_⟩
  intro i x g
  obtain ⟨vi,bx,⟨s,t,xy,yx,same⟩,fresh⟩ := read i x g
  exact ⟨vi.1,vi.2,.inl bx,fresh,s,t,.inr ⟨_,_,bx,by',xy⟩,.inr ⟨_,_,by',bx,yx⟩,
    xy,yx,same,cl_copy r same⟩

#print axioms cl_emits
#print axioms cl_finite
#print axioms cl_copy
#print axioms cl_store
#print axioms cl_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
