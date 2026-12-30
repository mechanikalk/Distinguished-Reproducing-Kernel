import BZcLocal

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Compare the two scans over spacings 2 through n−1, with no
    assumption on a signed total or a choice of sign. -/
def BZcChange (Q : X → X → Prop) (e o t n z : X) (G : X → X → Prop) : Prop :=
  ∃ a s y, rc_count Q e o a ∧ IntrinsicSum Q a e n ∧
    BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) n) o a s ∧
    BOScan Q e o (BLRest Q e o (BFsKeep Q o (BFsInside Q e o t) G)
      (BLWeight Q e o (BFsKeep Q o (BFsInside Q e o t) G)) n) o a y ∧
    IntrinsicSum Q s z y

/-- The complement of the support is exactly the *change in the middle
    scan* when the full and restricted rows have the same last weight. -/
def BZcMiddle (Q : X → X → Prop) (e o t n c : X) (G : X → X → Prop) : Prop :=
  BLWeight Q e o G n c ∧ BLWeight Q e o (BFsKeep Q o (BFsInside Q e o t) G) n c ∧
  ∀ z, BOTotal Q e o (BFsKeep Q o (fun a => ¬ BFsInside Q e o t a) G) n z →
    BZcChange Q e o t n z G

theorem bzc_cut (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (ha : rc_count Q e o a) (an' : IntrinsicSum Q a e n)
    (total : BOTotal Q e o F n x) (weight : BLWeight Q e o F n c)
    (index : BOTotal Q e o (BLIndex Q) n v) :
    ∃ s u, BOScan Q e o (BLRest Q e o F (BLWeight Q e o F) n) o a s ∧
      IntrinsicSum Q x s u ∧ IntrinsicSum Q u c v := by
  have coeff := bl_data w data
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,mid⟩ := bo_exists w (bl_rest_data w data coeff hn) (rc_null am_refl) ha
  obtain ⟨l,sc⟩ := plus s c
  obtain ⟨u,xs⟩ := plus x s
  exact ⟨s,u,mid,xs,defect_assoc w xs sc (bl_cut w data one coeff
    (bl_reproduce w data one) hn nn ne ha an' weight total mid index sc)⟩

theorem bzc_middle (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (left : BLWeight Q e o G n c)
    (right : BLWeight Q e o (BFsKeep Q o (BFsInside Q e o t) G) n c) :
    BZcMiddle Q e o t n c G := by
  refine ⟨left,right,?_⟩
  intro z rest
  obtain ⟨a,ha,an'⟩ := (rc_cases hn).resolve_left nn
  obtain ⟨v,index⟩ := (bo_sum_data w (bo_sum_data w (bl_index w))).1 n hn nn
  have split := bzb_split w data ht hn
  obtain ⟨x,u,_,full,part,_⟩ := split.1
  have uz := (split.2 x u z full part rest).1
  have unit : BFsInside Q e o t e := fun p hp pe => (bsp_avoid_unit w e p hp pe pe).elim
  obtain ⟨s,l,mid,xs,lc⟩ := bzc_cut w data one hn nn ne ha an' full left index
  obtain ⟨y,q,short,uy,qc⟩ := bzc_cut w (bfs_keep w data (bfs_inside w ht))
    (.inl ⟨unit,one⟩) hn nn ne ha an' part right index
  have lq := (an_group w).cancel (an_swap w lc) (an_swap w qc) am_refl
  obtain ⟨b,zs⟩ := (an_group w).reversible.toProbeSum.total z s
  have by' := (an_group w).cancel (az_rotate w uz zs xs) uy lq
  exact ⟨a,s,y,ha,an',mid,short,(ag_rows w am_refl am_refl by').mp (an_swap w zs)⟩

/-- At n all three readings retain exactly the chosen weight. -/
theorem bzc_compare (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e)
    (ht : rc_count Q e o t) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (clean : BSpAvoid Q e o r n) (inside : BFsInside Q e o t n)
    (obs : BLWeight Q e o G n c) :
    BZcMiddle Q e o t n c G ∧ BZcMiddle Q e o t n c (BSpRough Q e o r G) := by
  obtain ⟨part,full⟩ := bzc_shared w data ht hr nr hn nn clean inside obs
  have keep : BSpAvoid Q e o r e := fun p hp pe => (bsp_avoid_unit w e p hp pe pe).elim
  exact ⟨bzc_middle w data one ht hn nn ne obs
    (bzc_local w (bfs_keep w data (bfs_inside w ht)) hn nn
      (fun _ _ _ dn dx => .inl ⟨fun p hp pd => inside p hp (cd_trans w pd dn),dx⟩) obs),
    bzc_middle w (bsp_rough_data w data hr nr) (.inr ⟨keep,one⟩) ht hn nn ne full part⟩

#print axioms BZcChange
#print axioms BZcMiddle
#print axioms bzc_cut
#print axioms bzc_middle
#print axioms bzc_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
