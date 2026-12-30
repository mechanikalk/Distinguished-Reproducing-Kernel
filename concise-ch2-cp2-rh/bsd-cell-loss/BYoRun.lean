import BYoCap
import BPySteps
import BYjCell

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

/-- The same fixed prefix and insertion. A free extension also carries
    the complete successor run at the tested prime. -/
def BYoRun (Q : X → X → Prop) (e o A B h i j : X) (C : X → Prop)
    (F G : X → X → Prop) (x y p : X) : Prop :=
  BPySteps Q e o A B h p i C F G ∧ BPyStep Q e o A B p F G x y ∧
    (BUFree Q e o A B C x →
      BPySteps Q e o A B h p j (BUSpan Q e o A B C x) (BVInsert Q F x y) (BODiv Q e o G)) ∧
    ∃ t d, BYoScan Q e o A B p F x y t d

theorem byo_run (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pick : BVPick Q e o A B i C F)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (steps : BVOutside Q e o (fun p => BPySteps Q e o A B h p i C F G))
    (ij : IntrinsicSum Q i e j) (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x) :
    BVOutside Q e o (BYoRun Q e o A B h i j C F G x y) := by
  obtain ⟨chain,marks,_⟩ := bv_forget w pick
  have nj := roc_live w (bo_layer w (bu_reading w hA hB mask).1 path).1 ij
  refine bv_map (bv_join w steps (bv_join w (bv_avoid w marks pt.1 fresh)
    (bpy_step w hA hB mask nh marks path pt fresh))) ?_
  rintro p hp ⟨prior,avoid,read⟩
  refine ⟨prior,read,?_,byo_scan w hp read⟩
  intro free R start step
  exact step i j C F G x y (prior R start step) ij pt (avoid y) read (fun _ _ _ _ two pow mul =>
    (bsg_meet w hA hB mask nh (bo_more path ij) nj
      (bpy_reach w hA hB mask nh two pow mul) chain pt).mp free)

/-- The same two observed weights at each prime suffice at the successor
    layer. No choice of a new point or prefix as the prime varies. -/
theorem byo_fixed (w : rw_marked Q e o f M D P)
    (src : BOData Q e o (BUCoeff Q e o A B h))
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (runs : BVOutside Q e o (BYoRun Q e o A B h i j C F G x y)) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔
      BVOutside Q e o (fun p => BYoRun Q e o A B h i j C F G x y p ∧
        ∀ t d, BYoScan Q e o A B p F x y t d →
          BYoTest Q e o A B p j F (BODiv Q e o G) x y t d) := by
  have same : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl
  have next := bo_more path ij
  obtain ⟨hj,data⟩ := bo_layer w src next
  refine (bo_replace w src src same next am_refl).trans ?_
  constructor
  · intro thin
    exact bv_map runs fun _ hp run => ⟨run,fun _ _ scan => byo_forward w data hp scan thin⟩
  intro all
  apply byo_reverse (A := A) (B := B) (F := F) (x := x) (y := y) w data hj
  intro r hr
  obtain ⟨p,_,hp,_,⟨g,hg,_,rg⟩,run,ok⟩ := bv_witness w (bv_join w (bce_after w hr) all)
  obtain ⟨t,d,scan⟩ := run.2.2.2
  exact ⟨p,hp,⟨g,hg,rg⟩,t,d,scan,ok t d scan⟩

#print axioms BYoRun
#print axioms byo_run
#print axioms byo_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
