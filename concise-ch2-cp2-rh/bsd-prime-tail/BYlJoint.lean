import BYlMarks
import BYlGrid
import BYlTail
import BSpFactor
import BFsPrime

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Read the same complementary sum using the actual unmarked cells.
    The pairs are fixed before the endpoint and the reading are supplied. -/
theorem byl_collect (w : rw_marked Q e o f M D P)
    (marks : BYlMarks Q e o f K L A B h G) :
    ∃ C H b, rc_count Q e o b ∧
      ∀ n r v c, rc_count Q e o n → Within Q e o b n → BYlCut Q e o n r →
        BYlGrid Q e o G n r v c →
        BOScan Q e o (BLAt Q e o G
          (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r)
            (fun p a => ¬ CountDvd Q e o p h ∧
              ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n c := by
  obtain ⟨C,H,b,hb,all⟩ := marks
  refine ⟨C,H,b,hb,?_⟩
  rintro n r v c hn bn cut ⟨_,_,_,_,_,_,_,_,left,_⟩
  refine bqr_scan w ?_ left
  rintro p x _ _ pn ⟨a,u,pa,pu,au⟩
  rcases pa with ⟨⟨hp,large⟩,wa⟩|miss
  · obtain ⟨ph,m,y,s,pp,order,read,ya⟩ := all n r hn bn cut p a hp large pn wa
    exact ⟨y,u,.inl ⟨⟨hp,large⟩,ph,m,s,pp,order,read⟩,pu,am_move w au (am_rev ya) am_refl am_refl⟩
  exact ⟨a,u,.inr miss,pu,au⟩

def BYlSmall (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∃ r v c, BYlCut Q e o n r ∧ BYlGrid Q e o G n r v c ∧ BEBox Q e o m e n v

def BYlJoint (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h i : X) (G : X → X → Prop) : Prop :=
  (BUIndependent Q e o A B i ↔ BYlMarks Q e o f K L A B h G) ∧
  (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYlSmall Q e o G) ∧
  (∀ n r v, rc_count Q e o n → BYlCut Q e o n r →
    (BYlValue Q e o G n r v ↔ ∃ c, BYlGrid Q e o G n r v c)) ∧
  (BUIndependent Q e o A B i →
    ∃ C H b, rc_count Q e o b ∧
      ∀ n r v c, rc_count Q e o n → Within Q e o b n → BYlCut Q e o n r →
        BYlGrid Q e o G n r v c →
        BOScan Q e o (BLAt Q e o G
          (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r)
            (fun p a => ¬ CountDvd Q e o p h ∧
              ∃ m s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
                CountRead Q e o (BVLeft Q e o A B p H) m a s)) n) o n c)

theorem byl_joint (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BYlJoint Q e o f K L A B h i G := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have marks := byl_marks w sol ee kc lc hA hB mask nh path
  refine ⟨marks,?_,fun _ _ _ => byl_grid w data one fac,fun ind => byl_collect w (marks.mp ind)⟩
  refine ((bfs_thin w src path).trans (byl_tail w data)).trans ?_
  constructor
  · intro test m hm nm
    obtain ⟨b,hb,late⟩ := test m hm nm
    refine ⟨b,hb,?_⟩
    intro n hn nn bn
    obtain ⟨r,v,cut,value,box⟩ := late n hn nn bn
    obtain ⟨c,grid⟩ := (byl_grid w data one fac hn cut).mp value
    exact ⟨r,v,c,cut,grid,box⟩
  intro test m hm nm
  obtain ⟨b,hb,late⟩ := test m hm nm
  refine ⟨b,hb,?_⟩
  intro n hn nn bn
  obtain ⟨r,v,c,cut,grid,box⟩ := late n hn nn bn
  exact ⟨r,v,cut,(byl_grid w data one fac hn cut).mpr ⟨c,grid⟩,box⟩

#print axioms byl_collect
#print axioms BYlSmall
#print axioms BYlJoint
#print axioms byl_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
