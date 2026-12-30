import BInEarly
import BInStack

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A first contribution at r. The scan may take any signs later. -/
def BInFirst (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (r : X) : Prop :=
  (∀ d u, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d r → F d u → SameRow Q u o) ∧
  ∀ u, F r u → SameRow Q u e

theorem bin_before (w : rw_marked Q e o f M D P)
    (first : BInFirst Q e o F r) (xr : Smaller Q e o x r)
    (scan : BOScan Q e o F d x v) : SameRow Q v o := by
  refine scan (fun i z => Smaller Q e o i r → SameRow Q z o)
    (fun _ _ _ zo _ => zo) ?_ xr
  intro a b u z ha ih ab step br
  have uo := ih (read_smaller_back w ab br)
  rcases step with ⟨_,s,hit,us⟩|⟨_,uz⟩
  · have so := first.1 b s (rc_succ ha ab) (roc_live w ha ab) br hit
    exact am_trans (am_rev ((rc_add_zero w so).mp us)) uo
  exact am_trans (am_rev uz) uo

theorem bin_at (w : rw_marked Q e o f M D P)
    (first : BInFirst Q e o F r) (nr : ¬ SameRow Q r o)
    (rd : CountDvd Q e o r d) (scan : BOScan Q e o F d r v) : SameRow Q v e := by
  obtain ⟨a,u,_,prev,ar,step⟩ := (bo_cases scan).resolve_left (fun bad => nr bad.1)
  obtain ⟨_,s,hit,us⟩ := step.resolve_right (fun no => no.1 rd)
  have uo := bin_before w first ⟨e,count_one w,am_one_live w,ar⟩ prev
  exact am_trans (am_rev ((rc_add_zero w uo).mp (an_swap w us))) (first.2 s hit)

theorem bin_prefix (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (first : BInFirst Q e o F r) : BInFirst Q e o (BOScan Q e o F o) r :=
  ⟨fun _ _ _ _ small => bin_before w first small,
    fun _ => bin_at w first nr (cd_zero w hr am_refl)⟩

/-- On the column of two, the only first contribution after another
    proper divisor pass is the previous one reached by doubling. -/
theorem bin_double (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (pow : rpow_at Q e o n i r) (nr' : am_mul Q e o n r t)
    (first : BInFirst Q e o F r) : BInFirst Q e o (BInPass Q e o F) t := by
  obtain ⟨hr,nr⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  have ht := count_mul w prime.1 hr nr'
  have nt := aq_live w nr' prime.2.1 nr
  constructor
  · rintro x _ _ _ xt ⟨_,_,ax,scan⟩
    exact bin_early w hr ((ri_double w two).mp nr') first.1 xt ax scan
  intro b hit
  obtain ⟨u,ru⟩ := (bo_repeat_data w data).1 r hr nr
  obtain ⟨v,tv⟩ := data.1 t ht nt
  obtain ⟨z,tz⟩ := (bo_repeat_data w data).1 t ht nt
  have uv := bv_power w data prime pow nr' ru tv tz
  have vb := bin_add w data ht nt tv hit tz
  exact am_trans ((an_group w).cancel vb (an_swap w uv) am_refl)
    (bin_at w first nr (cd_self w hr) ru)

#print axioms BInFirst
#print axioms bin_before
#print axioms bin_at
#print axioms bin_prefix
#print axioms bin_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
