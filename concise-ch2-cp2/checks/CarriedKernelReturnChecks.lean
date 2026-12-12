import Drk.Papers.DistinguishedReproducingKernel.CarriedKernelReturn

open Drk.DRK.CarriedKernelReturn

#print axioms carriage
#print axioms actual_output
#print axioms exact_return_of_transition
#print axioms exact_return_of_branch
#print axioms no_branch_of_return_obstruction

-- The action evaluates the INTERNAL kernel: replacing it by zero returns zero.
example {X V S : Type*} [Zero V] (R : S → X → X) (s : S) :
    returnedKernel (fun _ => (0 : X → X → V)) R s = 0 := rfl

-- The chosen return can depend on full evolving state content, not a frozen F.
example {X V S : Type*} [Zero V] (K : X → X → V) (hK : K ≠ 0)
    (kernelIn : S → X → X → V) (extra : S → Prop) (R : S → X → X)
    (next : S → S) (s : S) :
    (proposal K hK kernelIn extra R next).action s =
      some ((fun x y => kernelIn s (R s x) (R s y)), next s) := rfl

-- Identity-return control: nonzero CONSTANT kernels do not force activity.
private def constantProposal :=
  proposal (fun _ _ : Unit => (1 : ℝ)) (by intro h; have := congrFun (congrFun h () ) (); norm_num at this)
    (fun _ : Unit => fun _ _ : Unit => (1 : ℝ)) (fun _ => True)
    (fun _ => id) id

private def constantDomain : constantProposal.AdmittedDomain where
  admitted := fun _ => True
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun _ => ⟨rfl, trivial⟩
  prior := fun _ => ⟨(), trivial, rfl⟩

private theorem constantBranch : constantDomain.ReproductiveBranch where
  nonempty := ⟨(), trivial⟩
  continues := fun _ => ⟨(), trivial, rfl, trivial⟩

#print axioms constantBranch
