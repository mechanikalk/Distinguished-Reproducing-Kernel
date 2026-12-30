import OPMixedOther


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Scale separation in the original candidate. The two exceptional
    powers have distinct bases. All primes other than p are small,
    and outside the two bases the same holds for every dividing power. -/
theorem op_mixed_separation {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hK : rc_count Q e o K) (hh : rc_count Q e o h) :
    ∃ N M', rc_count Q e o N ∧ IntrinsicSum Q h h M' ∧
      ∀ n c s p a y x, DivisorRead Q e o n c s →
        (¬ CountDvd Q e o d n) → IntrinsicSum Q n n s → Smaller Q e o N n →
        CountPrime Q e o p → CountDvd Q e o p n → am_mul Q e o p p a →
        am_mul Q e o p a y → am_mul Q e o K y x → Within Q e o n x →
        ∃ r k A i b, CountPrime Q e o r ∧ (¬ SameRow Q p r) ∧
          CountDvd Q e o A n ∧ rpow_at Q e o r k A ∧ Smaller Q e o M' k ∧
          DivisorRead Q e o A i b ∧ SameRow Q b p ∧ Smaller Q e o A p ∧
          ∀ q, CountPrime Q e o q → CountDvd Q e o q n → (¬ SameRow Q p q) →
            (∀ z, rpow_at Q e o q h z → Smaller Q e o z A) ∧
            ((¬ SameRow Q r q) → ∀ j Y W, rpow_at Q e o q j Y → CountDvd Q e o Y n →
              rpow_at Q e o Y h W → Smaller Q e o W A) := by
  obtain ⟨N,M',hN,dh,far⟩ := op_mixed_far w two three four hK hh
  refine ⟨N,M',hN,dh,?_⟩
  intro n c s p a y x read odd perfect big hp pn pp pa ky nx
  obtain ⟨m,q,r,k,A,f',b,R,j,i,L,u,g,Z,W,J,hm,pm,free,_,hr,rm,pow,power,bp,mk,_,_,
    ar,_,base,_,_,_,_,_,_,_,_,_,_,_,_,_,rows⟩ :=
    far n c s p a y x read odd perfect big hp pn pp pa ky nx
  have hR := (count_read_counts w base.2).1
  have mn : CountDvd Q e o m n := ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩
  have an := cd_trans w ⟨R,hR,ar⟩ mn
  have nk : ¬ SameRow Q k o := fun ko => read_no_back w mk
    ⟨M',count_add w hh hh dh,an_swap w ((rc_add_zero w ko).mpr am_refl)⟩
  have hA := op_period_power_count w hr.1 pow
  have ap := (op_bound w hp.1 hA).resolve_left fun pa' =>
    read_no_back w ((op_repeated_scan w hr pow power).1 nk)
      (within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr bp⟩ pa')
  exact ⟨r,k,A,f',b,hr,fun pr => free (cd_move w rm (am_rev pr) am_refl),an,pow,mk,power,bp,ap,
    fun _ hq qn diff => op_mixed_other w hp hm pm hr pow hR ar hh dh mk rows hq qn diff⟩

#print axioms op_mixed_separation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
