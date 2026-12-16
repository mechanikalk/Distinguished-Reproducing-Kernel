import StateRead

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


/-- For each ordered pair of old emissions, assign one fresh row.
    Every probe and both label orders agree at the new edge itself.
    T is exactly one round of comparisons on the old next state
    together with these assigned points. -/
def se_store (K : X → X → X → Prop) (S T : X → Prop) (y : X) :=
  ∃ F : X × X → X → Prop,
    (∀ u v, cl_emits K S u → cl_emits K S v → ∃ x, F (u,v) x) ∧
    (∀ i x z, F i x → F i z → x=z) ∧
    (∀ i j x z, F i x → F j z → SameRow (Links K) x z → i=j) ∧
    (∀ i x, F i x → cl_emits K S i.1 ∧ cl_emits K S i.2 ∧ T x ∧
      (∀ w, Growth.Step K S w → ¬ SameRow (Links K) x w) ∧
      SameProbes (Links K) i.1 i.2 x y ∧
      (∀ z, (K i.1 i.2 z ↔ K x y z) ∧ (K i.2 i.1 z ↔ K y x z)) ∧
      ∃ s t, Growth.Seen K T x y s ∧ Growth.Seen K T y x t) ∧
    ∀ z, T z ↔ Growth.Step K (fun w => Growth.Step K S w ∨ ∃ i, F i w) z

theorem se_build (r : ReturnsAt K e f o) (fs : Batch S)
    (hy : Growth.Step K S y) (ny : ¬ Origin (Links K) y) :
    ∃ T : X → Prop, Batch T ∧ (∀ x, Growth.Step K S x → T x) ∧ se_store K S T y := by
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
  let R := fun (i : X × X) (x : X) => SameProbes (Links K) i.1 i.2 x y
  have fv : Batch V := cl_pairs fu fu
  have step := Release.finite_next r fs
  obtain ⟨_,_,_,F,get,one,read,pin⟩ :=
    cl_allocate (Q:=Links K) fv step split R (fun i _ _ ft => st_at r ny i.1 i.2 ft)
  have ff : Batch (fun w => ∃ i, F i w) := by
    apply Release.reindex (script_sign_image fv F get (fun i _ => one i))
    intro w
    exact ⟨fun ⟨i,g⟩ => ⟨i,(read i w g).1,g⟩,fun ⟨i,_,g⟩ => ⟨i,g⟩⟩
  let B := fun w => Growth.Step K S w ∨ ∃ i, F i w
  have by' : B y := .inl hy
  refine ⟨Growth.Step K B,Release.finite_next r (cl_union step ff),
    fun x hx => .inl (.inl hx),F,fun u v a b => get (u,v) ⟨a,b⟩,one,pin,?_,fun _ => Iff.rfl⟩
  intro i x g
  obtain ⟨vi,_,same,fresh⟩ := read i x g
  have bx : B x := .inr ⟨i,g⟩
  obtain ⟨s,xy⟩ := Escape.table_value r x y
  obtain ⟨t,yx⟩ := Escape.table_value r y x
  exact ⟨vi.1,vi.2,.inl bx,fresh,same,cl_copy r same,s,t,
    ⟨.inl bx,.inl by',.inr ⟨_,_,bx,by',xy⟩,xy⟩,
    ⟨.inl by',.inl bx,.inr ⟨_,_,by',bx,yx⟩,yx⟩⟩

#print axioms se_store
#print axioms se_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
