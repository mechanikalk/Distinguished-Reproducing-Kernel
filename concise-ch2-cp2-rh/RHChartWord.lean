import RHAutomorphyCycle
import RHChartCovariance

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {ι κ : Type} {α β : ι} {Y Z' : ι → X}
variable {H : (ι → ι → X → Prop) → X → Prop}

/-- A word can be lifted along a surjection, with independently specified
    names for its two ends. Only an intermediate vertex is picked per step. -/
theorem word_over (path : EdgeWord Q e o α β H) (p : κ → ι) (onto : ∀ j, ∃ i, p i = j)
    (a b : κ) (pa : p a = α) (pb : p b = β) :
    ∃ G, EdgeWord Q e o a b G ∧ ∀ U x, H U x ↔ G (fun i j => U (p i) (p j)) x := by
  refine path (fun u v F => ∀ a b, p a = u → p b = v →
    ∃ G, EdgeWord Q e o a b G ∧ ∀ U x, F U x ↔ G (fun i j => U (p i) (p j)) x)
    ?_ ?_ a b pa pb
  · intro _ _ i j h g
    cases h
    cases g
    exact ⟨_,word_edge,fun _ _ => Iff.rfl⟩
  intro _ j _ _ ih i k pi pk
  obtain ⟨m,pm⟩ := onto j
  obtain ⟨G,word,eq⟩ := ih i m pi pm
  refine ⟨_,word_snoc (γ:=k) word,?_⟩
  cases pm
  cases pk
  intro U x
  constructor
  · rintro ⟨a,b,h,g,s⟩
    exact ⟨a,b,(eq U a).mp h,g,s⟩
  rintro ⟨a,b,h,g,s⟩
  exact ⟨a,b,(eq U a).mpr h,g,s⟩

/-- Put the actual image lift in each vertex name. There is no chosen
    function from the original index type to homogeneous images. -/
theorem chart_word (path : EdgeWord Q e o α α H)
    (move : ∀ j, ChartPart Q e o R (Y j) (Z' j)) :
    ∃ (κ : Type) (p : κ → ι) (C : κ → X × X) (i : κ), ∃ G,
      (∀ j, R (e,Y (p j)) (C j)) ∧
      (∀ j, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (e,Z' (p j)) (C j)) ∧
      EdgeWord Q e o i i G ∧ ∀ U x, H U x ↔ G (fun a b => U (p a) (p b)) x := by
  let V := {t : ι × (X × X) // R (e,Y t.1) t.2 ∧
    ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (e,Z' t.1) t.2}
  let p := fun t : V => t.val.1
  have onto (j : ι) : ∃ i, p i = j := by
    obtain ⟨l,nl,U,h,s⟩ := move j
    exact ⟨⟨(j,U),h,l,nl,s⟩,rfl⟩
  obtain ⟨i,pi⟩ := onto α
  obtain ⟨G,hg,eq⟩ := word_over path p onto i i pi pi
  exact ⟨V,p,fun t => t.val.2,i,G,fun t => t.property.1,fun t => t.property.2,hg,eq⟩

theorem chart_cycle (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : hs_preserves Q e o sign R) (path : EdgeWord Q e o α α H)
    (move : ∀ j, ChartPart Q e o R (Y j) (Z' j)) :
    CycleProduct Q e o sign (fun i => (e,Y i)) H x ↔
    CycleProduct Q e o sign (fun i => (e,Z' i)) H x := by
  obtain ⟨_,p,C,_,_,act,scale,h,eq⟩ := chart_word path move
  exact (eq (fun i j => CycleEdge Q e o sign (e,Y i) (e,Y j)) x).trans
    ((automorphy_cycle (A:=fun i => (e,Y (p i))) (B:=fun i => (e,Z' (p i))) (sign:=sign)
      w pin h scale (fun i j => law (act i) (act j))).trans
      (eq (fun i j => CycleEdge Q e o sign (e,Z' i) (e,Z' j)) x).symm)

theorem chart_plus_word (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : hs_preserves Q e o true R) (path : EdgeWord Q e o α α H)
    (move : ∀ j, ChartPart Q e o R (Y j) (Z' j)) (ck : rc_count Q e o k) :
    H (fun i j => Amplitude Q e o (WeightAt Q e o (fun a b => hs_pair Q e o true e a e b) k)
      (Y i) (Y j)) x ↔
    H (fun i j => Amplitude Q e o (WeightAt Q e o (fun a b => hs_pair Q e o true e a e b) k)
      (Z' i) (Z' j)) x := by
  obtain ⟨_,p,C,_,_,act,scale,h,eq⟩ := chart_word path move
  let L := WeightAt Q e o (fun a b => hs_pair Q e o true e a e b) k
  exact (eq (fun i j => Amplitude Q e o L (Y i) (Y j)) x).trans
    ((automorphy_compact (Y:=fun i => Y (p i)) (Z':=fun i => Z' (p i)) w pin h scale
      (fun i j => law (act i) (act j)) ck).trans
      (eq (fun i j => Amplitude Q e o L (Z' i) (Z' j)) x).symm)

theorem chart_minus_word (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : hs_preserves Q e o false R) (path : EdgeWord Q e o α α H)
    (move : ∀ j, ChartPart Q e o R (Y j) (Z' j)) (ball : ∀ j, rball Q e o (Y j))
    (ck : rc_count Q e o k) :
    H (fun i j => Amplitude Q e o (WeightAt Q e o (InverseEntry Q e o) k) (Y i) (Y j)) x ↔
    H (fun i j => Amplitude Q e o (WeightAt Q e o (InverseEntry Q e o) k) (Z' i) (Z' j)) x := by
  obtain ⟨_,p,C,_,_,act,scale,h,eq⟩ := chart_word path move
  have target (i : ι) : rball Q e o (Z' i) := by
    obtain ⟨_,hi⟩ := move i
    exact (ball_lift_iff w law hi).mp (ball i)
  let L := WeightAt Q e o (InverseEntry Q e o) k
  exact (eq (fun i j => Amplitude Q e o L (Y i) (Y j)) x).trans
    ((automorphy_partner (Y:=fun i => Y (p i)) (Z':=fun i => Z' (p i)) w pin h scale
      (fun i j => law (act i) (act j)) (fun i => ball (p i)) (fun i => target (p i)) ck).trans
      (eq (fun i j => Amplitude Q e o L (Z' i) (Z' j)) x).symm)

#print axioms word_over
#print axioms chart_word
#print axioms chart_cycle
#print axioms chart_plus_word
#print axioms chart_minus_word
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
