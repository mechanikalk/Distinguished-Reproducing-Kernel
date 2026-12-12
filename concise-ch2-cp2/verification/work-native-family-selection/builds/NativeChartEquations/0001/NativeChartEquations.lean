import NativeAdmittedInputs

/-! A candidate family is tested directly on compact events and row
presentations. The rule below calculates the signed observations, the
moving direction, and the row images. Generation of the output, agreement
on different presentations, and admission at the next step follow. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1700000
namespace Concise.NativeChartEquations
open NativeAdmittedInputs
open NativeJointSigned (Family Input NOutput direction phase action move fields content_next
  selected_specified specified_eq_selected seed)
open NativeReproduction (Events events_iff)
open NativeCompletedScalarAlgebra (Scalar)
variable {m : Nat} {I : Type}

def calculated (w : CompactEvent m) (sign : Bool) (r : Rows I) : NOutput I :=
  let s := input w sign r
  let k := fun x y => signed w sign (action s x) (action s y)
  (k,k,phase s,action s (direction s),
    expand (signed w sign) (fun i => (r i).map (move s)))

def answers (f : Family I) {sign : Bool} (s : Input sign I) : NOutput I :=
  (f.1 sign,f.2 sign s)

def Equations (f : Family I) : Prop :=
  ∀ m (w : CompactEvent m) sign (r : Rows I),
    answers f (input w sign r)=calculated w sign r

theorem satisfies (I : Type) : Equations (NativeJointSigned.selected I) := by
  intro n w sign r
  let s := input w sign r
  have hk := fields s
  apply Prod.ext
  · exact hk.1
  · refine Prod.ext (hk.2.1.trans hk.1) (Prod.ext hk.2.2.1 (Prod.ext hk.2.2.2.1 ?_))
    funext i
    exact (content_next s i (r i) (expand_eq w sign r i)).trans
      (expand_eq w sign (fun j => (r j).map (move s)) i).symm

theorem agreement (f : Family I) (hf : Equations f) {sign : Bool} (s : Input sign I) :
    answers f s=answers (NativeJointSigned.selected I) s := by
  obtain ⟨w,r,rfl⟩ := input_surjective s
  exact (hf _ w sign r).trans (satisfies I _ w sign r).symm

theorem unique (f : Family I) (hf : Equations f) : f=NativeJointSigned.selected I :=
  Prod.ext (funext fun sign => congrArg Prod.fst (agreement _ hf (seed sign I)))
    (funext fun _ => funext fun s => congrArg Prod.snd (agreement _ hf s))

theorem equations_iff (f : Family I) : Equations f ↔ Events f := by
  rw [events_iff]
  constructor
  · intro hf
    rw [unique f hf]
    exact selected_specified I
  · intro hf
    rw [specified_eq_selected f hf]
    exact satisfies I

theorem presentation_independent {n : Nat} (w : CompactEvent m) (v : CompactEvent n)
    (sign : Bool) (r t : Rows I) (he : assemble w sign r=assemble v sign t) :
    calculated w sign r=calculated v sign t := by
  have h : input w sign r=input v sign t := Subtype.ext he
  rw [← satisfies I m w sign r,← satisfies I n v sign t,h]

/-- The same event equations regenerate a compact presentation of the next
state, with arbitrary index type and all section values included. -/
theorem regenerated (w : CompactEvent m) (sign : Bool) (r : Rows I) :
    ∃ (v : CompactEvent 2) (t : Rows I), assemble v sign t=(calculated w sign r).2 := by
  rw [← satisfies I m w sign r]
  obtain ⟨v,t,he⟩ := input_surjective (NativeJointSigned.successor (input w sign r))
  exact ⟨v,t,congrArg Subtype.val he⟩

end Concise.NativeChartEquations
