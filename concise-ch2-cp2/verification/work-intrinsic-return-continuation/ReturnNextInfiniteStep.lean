import ReturnNextInfiniteNext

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

variable {C : Nat → X × X → X}

/-- The unique bounding label and least valid code remove both
    dependencies on the existential choices in a single extension. -/
theorem nx_inf_step (r : ReturnsAt K e f o) (test : sy_table K)
    (split : ∀ a b : X, a=b ∨ a≠b) (codes : nx_inf_codes X C)
    (fs : Batch S) (live : ∃ z, S z) (p : X) :
    cl_larger K S (nx_inf_next K C S p) ∧ nx_inf_next K C S p p := by
  obtain ⟨y,top⟩ := cl_top r ((sy_table_iff r).mp test) fs live
  obtain ⟨n,good,least⟩ := nx_inf_least (fun n => nx_inf_valid K S y (C n))
    (fun _ => nx_inf_test r fs split _ _) (nx_inf_supply r test codes fs top)
  let I := nx_inf_old K S
  let B := fun x => Growth.Step K S x ∨ ∃ i, I i ∧ C n i=x
  have make (z) (ok : Growth.Step K B z ∨ z=p) : nx_inf_next K C S p z :=
    ⟨y,n,top,good,least,ok⟩
  have fi : Batch I := cl_pairs (cl_finite r fs) (cl_finite r fs)
  have fb : Batch B := cl_union (Release.finite_next r fs)
    (script_sign_image fi (fun i x => C n i=x) (fun _ _ => ⟨_,rfl⟩)
      (fun _ _ _ _ a b => a.symm.trans b))
  have cover : Batch (nx_inf_next K C S p) := by
    apply Release.reindex (Release.insert p (Release.finite_next r fb))
    intro z
    refine ⟨?_,make z⟩
    rintro ⟨w,k,high,pass,minimal,hz⟩
    obtain rfl := cl_unique r top high
    obtain rfl := Nat.le_antisymm (least k pass) (minimal n good)
    exact hz
  obtain ⟨m,sm,mm⟩ := top.1
  have by' : B y := .inl (.inr ⟨m,m,sm,sm,mm⟩)
  refine ⟨⟨cover,fun x sx => make x (.inl (.inl (.inl sx))),y,top,cl_outside r top,
    fun i x => I i ∧ C n i=x,fun a b h g => ⟨_,⟨h,g⟩,rfl⟩,?_,?_,?_⟩,make p (.inr rfl)⟩
  · exact fun _ _ _ a b => a.2.symm.trans b.2
  · rintro i j _ _ ⟨hi,rfl⟩ ⟨hj,rfl⟩ row
    exact (good i hi).2.1 j hj ((split _ _).resolve_right (r.thin row))
  rintro i _ ⟨hi,rfl⟩
  obtain ⟨fresh,_,a,b,l,h,same⟩ := good i hi
  have bx : B (C n i) := .inr ⟨i,hi,rfl⟩
  exact ⟨hi.1,hi.2,make _ (.inl (.inl bx)),fun t st row => r.thin row (fresh t st),
    a,b,make _ (.inl (.inr ⟨_,_,bx,by',l⟩)),make _ (.inl (.inr ⟨_,_,by',bx,h⟩)),
    l,h,same,cl_copy r same⟩

/-- One history covering the carrier, with a valid finite transition
    at every index. The recursion has values of type X → Prop. -/
theorem nx_inf_chain (r : ReturnsAt K e f o) (test : sy_table K)
    (split : ∀ a b : X, a=b ∨ a≠b) (codes : nx_inf_codes X C)
    (schedule : Nat → X) (fs : Batch S) (live : ∃ z, S z) :
    ∃ A : Nat → X → Prop, A 0 = S ∧ ∀ n,
      Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ A (n+1) (schedule n) := by
  let A := Nat.rec (motive := fun _ => X → Prop) S
    (fun n U => nx_inf_next K C U (schedule n))
  have each (n) : Batch (A n) ∧ ∃ z, A n z := by
    induction n with
    | zero => exact ⟨fs,live⟩
    | succ n ih =>
      have h := nx_inf_step r test split codes ih.1 ih.2 (schedule n)
      exact ⟨h.1.1,_,h.2⟩
  exact ⟨A,rfl,fun n => ⟨(each n).1,
    nx_inf_step r test split codes (each n).1 (each n).2 (schedule n)⟩⟩

#print axioms nx_inf_step
#print axioms nx_inf_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
