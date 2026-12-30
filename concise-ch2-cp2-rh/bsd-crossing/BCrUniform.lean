import BCrAlign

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Choose b before d. All supported patterns with d*b ≤ N are
    tested at the same endpoint N of the original scale. -/
def BCrUniform (Q : X → X → Prop) (e o t : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧
      ∀ d x N v, rc_count Q e o d → ¬ SameRow Q d o →
        (∀ q, CountPrime Q e o q → CountDvd Q e o q d → CountDvd Q e o q t) →
        am_mul Q e o d b x → rc_count Q e o N → ¬ SameRow Q N o → Within Q e o x N →
        BOTotal Q e o (BSlSlice Q e o d t G) N v → BEBox Q e o m e N v

/-- Read depth zero of a specified row without changing its values. -/
theorem bcr_zero (w : rw_marked Q e o f M D P) (data : BOData Q e o G) :
    BOFades Q e o G o ↔ BOThin Q e o G :=
  bo_replace w data data (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl)
    (bo_begin am_refl) am_refl

/-- The common cutoff condition is equivalent to the exact test on G.
    The unit pattern gives the reverse implication. -/
theorem bcr_uniform (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BOThin Q e o G ↔ BCrUniform Q e o t G := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have he := count_one w
  have ne := am_one_live w
  constructor
  · intro thin m hm nm
    have early := (bsl_layer w hA hB mask path ht nt).mpr ((bcr_zero w data).mpr thin)
    have whole := (bcr_zero w (bsp_rough_data w data ht nt)).mp early
    obtain ⟨j,hj,nj,align⟩ := bcr_align w hA hB mask path ht nt hm nm
    obtain ⟨a,ha,all⟩ := (be_after w).mp whole j hj nj
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨p,two⟩ := plus e e
    obtain ⟨b,ap⟩ := plus a p
    refine ⟨b,count_add w ha (rc_succ he two) ap,?_⟩
    intro d x N v hd nd dt db hN nN xn hit
    refine align a p b ha two ap d x N v hd nd dt db hN nN xn hit ?_
    intro r u hr ar _ obs
    rcases hs_row_cases w r o with ro|nr
    · exact ⟨o,o,o,am_move w (am_zero_right w (cd_axis w hj)) am_refl
        (am_rev (bk_empty w ro obs)) am_refl,
        am_move w am_zero_left (am_rev ro) am_refl am_refl,am_one_left,be_self w (rc_null am_refl)⟩
    exact all r u hr nr ar obs
  intro together
  have one := bk_unit w (bu_start am_refl am_refl) path
  have et : CountDvd Q e o e t := ⟨t,ht,am_one_left⟩
  refine (bcr_zero w data).mp ((bsl_test w hA hB mask path he ne ht nt et one ne
    (rc_null am_refl)).mp ((bcr_zero w (bsl_data w data he ne ht nt)).mpr ((be_after w).mpr ?_)))
  intro m hm nm
  obtain ⟨b,hb,all⟩ := together m hm nm
  exact ⟨b,hb,fun n v => all e b n v he ne (fun _ _ q => cd_trans w q et) am_one_left⟩

#print axioms BCrUniform
#print axioms bcr_zero
#print axioms bcr_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
