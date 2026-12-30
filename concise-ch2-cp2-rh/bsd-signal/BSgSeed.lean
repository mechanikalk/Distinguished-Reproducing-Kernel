import BSgBridge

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

/-- On the selected prime cube the contact point alone supplies
    fitted lists at every layer. None of these new marks can serve
    as a fresh step over its span. -/
def BSgSeed (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ n p c z y h, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
    PrimeEquation Q e o i p ∧ hs_cube Q e o n c ∧ BSDCubic Q e o K L i p n c ∧
    BUPoint Q e o o c z y ∧ BUFree Q e o o c (fun _ => False) z ∧
    BUMask Q e o o c h ∧ ¬ SameRow Q h o ∧
    ∀ s d t, rpow_at Q e o n s d → am_mul Q e o n d t →
      (∀ G, BORepeat Q e o (BUCoeff Q e o o c h) e G → BSgRealize Q e o o c n t G) ∧
      ∀ j G, BORepeat Q e o (BUCoeff Q e o o c h) j G →
        ∃ H, BCuList Q e o o c j H ∧ BSgFit Q e o o c H G ∧
          ∀ a b, H a b → BPoAt Q e o n t a ∧ BUSpan Q e o o c (fun _ => False) z a ∧
            ¬ BSgFresh Q e o o c (BUSpan Q e o o c (fun _ => False) z) G a b

theorem bsg_seed (w : rw_marked Q e o f M D P) (src : BInSeed Q e o K L i) :
    BSgSeed Q e o K L i := by
  obtain ⟨n,p,c,_,z,_,y,h,two,prime,_,eq,_,cube,curve,_,_,_,pt,_,free,first,mask,nh,_⟩ := src
  have hc := bp_whole_cube w (.inl prime.1) cube
  have zero : Whole Q e o o := .inl (rc_null am_refl)
  have old : BUClosed Q e o o c (fun _ => False) :=
    (bu_closed w (bu_begin (s:=o) am_refl)).2
  refine ⟨n,p,c,z,y,h,two,prime,eq,cube,curve,pt,free,mask,nh,?_⟩
  intro s d t pow nt
  have reach := bmo_reach w two prime zero hc mask nh pow nt
  refine ⟨fun _ path => (bsg_rank w zero hc mask nh path reach).mp first,?_⟩
  intro j G path
  have hj := (bo_layer w (bu_reading w zero hc mask).1 path).1
  obtain ⟨H,list,_,_,_,_,all⟩ := bsg_many w reach old hj ⟨y,pt⟩ free
  refine ⟨H,list,(bsg_fit w zero hc mask nh list path).mpr am_refl,?_⟩
  intro a b hit
  obtain ⟨za,ta,_⟩ := all a b hit
  exact ⟨ta,za,fun test => bsg_outside w (bcu_points w list a b hit) test za⟩

#print axioms BSgSeed
#print axioms bsg_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
