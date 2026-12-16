import NativeGenerationSolution

/-! Compare the supported solution with the tests on the full table.
Both measurements, with no additional input, support the same level
construction on their recovered contacts. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

theorem Verified.solution (k : Verified K) :
    ∃ e f i S b, let Q := TableEdges K
      SupportedGeneration Q e f i ∧ GenerationReport Q e f i ∧ Planar Q e f ∧
      Agree K (Recompute K) ∧ (Pole K ↔ b=false) ∧ Agree K (Dual Q e b) ∧
      TableSelected K S ∧ S e i ∧ TableSelected K (Reverse S) ∧
      (¬ ∀ x y, S x y ↔ S y x) ∧
      (∀ T, TableSelected K T ↔ (∀ x y, S x y ↔ T x y) ∨ (∀ x y, S x y ↔ T y x)) ∧
      Produced Q e (ReadQ K) ∧ Produced Q e (ReadS K) ∧
      ∀ A, Produced Q e A → FromReading Q e A ∧ Equator A i ∧ Agree K (Flow.Signed A b) ∧
        (∀ d, Verified (Flow.Signed A d) ∧ TableSelected (Flow.Signed A d) S) ∧
        SupportedGeneration (Flow.Contact A) e f i := by
  have ret := verified_iff.mp k
  obtain ⟨e,f,i,S,b,c,m,sel,first,_,r,t,a⟩ := ret.output
  obtain ⟨rev,ne,all⟩ := ret.1.two sel
  have h := c.inputs
  have clean := m.bootstrap.clean
  have act := (selected_iff m.panel clean b a).mp sel
  have report := generation_report h
  have pl := planar_iff.mpr m.plane
  obtain ⟨q,s⟩ := reads r
  refine ⟨e,f,i,S,b,supported_generation.mp h,report,pl,r.again,t,a,
    sel,first,rev,ne,all,.inl q,.inr s,?_⟩
  intro A u
  obtain ⟨read,test,out⟩ := report.read pl.sweep A u
  have d := read.decoded
  exact ⟨read,test,fun x y z => (a x y z).trans (d.arithmetic.signed b x y z).symm,
    fun l => ⟨out l,(selected_iff m.panel clean l (d.arithmetic.signed l)).mpr act⟩,
    supported_generation.mp (transfer_three h d.decodes.contact)⟩

theorem exact_table : Verified K ↔
    ∃ e f i b, let Q := TableEdges K
      SupportedGeneration Q e f i ∧ Sweep Q e ∧ Agree K (Dual Q e b) := by
  constructor
  · intro k
    obtain ⟨e,f,i,_,b,s,_,p,_,_,a,_⟩ := k.solution
    exact ⟨e,f,i,b,s,p.sweep,a⟩
  · rintro ⟨e,f,i,b,s,move,a⟩
    have g := (generation_report (supported_generation.mpr s)).table move K b
    exact (g.2 (g.1.mpr a)).1

#print axioms Verified.solution
#print axioms exact_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
