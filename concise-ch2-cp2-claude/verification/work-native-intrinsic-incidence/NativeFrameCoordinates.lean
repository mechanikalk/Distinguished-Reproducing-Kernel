import NativePlaneLanguage

/-! The map (a,b) ↦ a e + b f for an orthonormal pair in dimension two.
Its Gram determinant gives surjectivity and its overlaps give the rotation. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram
open NativeSelection NativeCompletedScalarAlgebra
open NativeRelationSelection (orthogonal)
open NativeIncidencePlane (ChartMap)
open NativeReturnObservations (overlap_star)
variable {e f : Vec 2}

private def combine (e f x : Vec 2) : Vec 2 := fun i => x 0*e i+x 1*f i

private theorem linear (x y : Vec 2) :
    overlap (combine e f x) y=x 0*overlap e y+x 1*overlap f y := by
  rw [overlap_two,overlap_two,overlap_two]
  unfold combine
  grind only

private theorem trace_zero (ho : overlap e f=0) : pairTrace e f=0 := by
  rw [pairTrace_eq,← overlap_star e f,ho,star_zero]
  grind only

variable (he : overlap e e=1) (hf : overlap f f=1) (ho : overlap e f=0)
include he hf ho

private theorem components (x : Vec 2) :
    overlap (combine e f x) e=x 0 ∧ overlap (combine e f x) f=x 1 := by
  rw [linear,linear,← overlap_star e f,he,hf,ho,star_zero]
  constructor <;> grind only

private theorem combine_overlap (x y : Vec 2) :
    overlap (combine e f x) (combine e f y)=overlap x y := by
  rw [linear,← overlap_star (combine e f y) e,← overlap_star (combine e f y) f,
    (components he hf ho y).1,(components he hf ho y).2,overlap_two]

private theorem spans (x : Vec 2) : ∃ a b, combine e f (vec a b)=x := by
  let d := e 0*f 1-e 1*f 0
  let q := star (e 0)*star (f 1)-star (e 1)*star (f 0)
  have hd : d*q=1 := by
    calc
      d*q = overlap e e*overlap f f-overlap e f*overlap f e := by
        simp only [d,q,overlap_two]
        grind only
      _ = 1 := by rw [he,hf,ho]; grind only
  let a := (x 0*f 1-x 1*f 0)*q
  let b := (e 0*x 1-e 1*x 0)*q
  refine ⟨a,b,vec_ext _ _ ?_ ?_⟩
  · change a*e 0+b*f 0=x 0
    unfold a b
    unfold d at hd
    grind only
  · change a*e 1+b*f 1=x 1
    unfold a b
    unfold d at hd
    grind only

private theorem rotate (a b : Scalar) :
    generator e f (combine e f (vec a b))=combine e f (vec b (-a)) := by
  funext i
  rw [generator,(components he hf ho _).2,(components he hf ho _).1,trace_zero ho]
  change b*e i-a*f i+0*_=b*e i+(-a)*f i
  grind only

theorem coordinates : ∃ C : ChartMap (@orthogonal 2), C.E=e ∧ C.F=f ∧
    ∀ a b, generator e f (C.xy a b)=C.xy b (-a) := by
  let C : ChartMap (@orthogonal 2) := {
    atPoint := combine e f
    onto := spans he hf ho
    inj := by
      intro x y h
      have hx := components he hf ho x
      rw [h] at hx
      exact vec_ext _ _ (hx.1.symm.trans (components he hf ho y).1)
        (hx.2.symm.trans (components he hf ho y).2)
    incidence := by
      intro x y
      unfold orthogonal
      rw [combine_overlap he hf ho] }
  refine ⟨C,?_,?_,rotate he hf ho⟩
  · funext i
    change 1*e i+0*f i=e i
    grind only
  · funext i
    change 0*e i+1*f i=f i
    grind only

theorem frame_joint : Joint e f := by
  intro sign
  refine ⟨he,?_,admits_of_isometry e f ?_ sign⟩
  · rw [trace_formula,trace_zero ho]
    grind only
  · intro x y
    obtain ⟨a,b,rfl⟩ := spans he hf ho x
    obtain ⟨c,d,rfl⟩ := spans he hf ho y
    rw [rotate he hf ho,rotate he hf ho,combine_overlap he hf ho,combine_overlap he hf ho,
      overlap_two,overlap_two]
    change b*star d+(-a)*star (-c)=a*star c+b*star d
    rw [star_neg]
    grind only

#print axioms coordinates
#print axioms frame_joint
end Concise.NativeIncidenceDiagram
