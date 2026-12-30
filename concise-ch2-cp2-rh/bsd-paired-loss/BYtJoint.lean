import BYtDirect
import BYtSmall
import BYtGap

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

/-- A choice of the next independent direction and its proper tangent
    give separated readings on the same support. Both remainders test
    the same successor, at the same clearing factor. -/
def BYtJoint (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G j, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j →
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
      (∀ d, rc_count Q e o d → ¬ SameRow Q d o →
        BYtTogether Q e o t d G ∧ BYtGap Q e o t d G ∧ ∀ W, BOData Q e o W → BYtWeight Q e o t d W →
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYtSmall Q e o G W)) ∧
      ∀ C F x y, BVPick Q e o A B i C F → BUPoint Q e o A B x y → BUFree Q e o A B C x →
        ∃ a b z c l d r, BULine Q e o A B x x a ∧ BYsCut Q e o A B C x a ∧
          BUPoint Q e o A B a b ∧ BUFree Q e o A B C a ∧
          BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
          BVPick Q e o A B j (BUSpan Q e o A B C a) (BVInsert Q F a b) ∧
          IntrinsicSum Q y z o ∧ IntrinsicSum Q b c o ∧
          IntrinsicSum Q e e l ∧ IntrinsicSum Q l l d ∧
          BYtPair Q e o A B t d r F x y z a b c ∧
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYtSmall Q e o G (BYtMark Q e o A B r F x y z)) ∧
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYtSmall Q e o G (BYtMark Q e o A B r F a b c))

theorem byt_joint (w : rw_marked Q e o f M D P)
    (core : BYtCore Q e o) : BYtJoint Q e o := by
  intro A B h hA hB mask nh i G j path ij
  have first := (bu_reading w hA hB mask).1
  have data := (bo_layer w first path).2
  have step := bo_more path ij
  have refl : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun a _ _ ha na => first.2.2 a a _ _ ha na am_refl
  have fade := bo_replace w first first refl step am_refl
  obtain ⟨t,ht,nt,_,bound,both⟩ := core A B h hA hB mask nh j _ step
  have rule : ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
      BYtTogether Q e o t d G ∧ BYtGap Q e o t d G ∧ ∀ W, BOData Q e o W → BYtWeight Q e o t d W →
        (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BYtSmall Q e o G W) := by
    intro d hd nd
    have all := byt_together w data (bound d hd nd)
    exact ⟨all,byt_gap w data all,fun _ coeff weight => fade.trans (byt_small w data all coeff weight)⟩
  refine ⟨t,ht,nt,rule,?_⟩
  intro C F x y pick pt free
  obtain ⟨chain,list,sub⟩ := bv_forget w pick
  have closed := (bu_closed w chain).2
  obtain ⟨⟨a,line,ne⟩,all⟩ := bys_all w hA hB mask nh closed ⟨y,pt⟩ free bu_seed free.1
  have cut := all a line ne
  have other := bu_replace free cut.1 cut.2.1
  obtain ⟨_,_,b,_,_,chord⟩ := byr_chord w line
  have second := chord.2.2.1
  have fresh : ∀ u, BUFree Q e o A B C u → BVFresh Q F u :=
    fun u f' v q hit uv => f'.1 (closed.2.1 v u (sub v q hit) (am_rev uv))
  have grp := an_group w
  obtain ⟨z,yz,_⟩ := grp.inverse y
  obtain ⟨c,bc,_⟩ := grp.inverse b
  obtain ⟨l,two⟩ := grp.reversible.toProbeSum.total e e
  obtain ⟨d,four⟩ := grp.reversible.toProbeSum.total l l
  obtain ⟨r,pair⟩ := both i F x y z a b c l d list pt (fresh x free)
    (byr_live w hA hB mask nh closed free pt) yz second (fresh a other)
    (byr_live w hA hB mask nh closed other second) bc ne two four
  have hl := rc_succ (count_one w) two
  have nd := (ro_rise w (roc_nonnegative w hl)
    ⟨roc_nonnegative w hl,roc_live w (count_one w) two⟩ four).2
  have read := (rule d (count_add w hl hl four) nd).2.2
  obtain ⟨⟨left,wl⟩,⟨right,wr⟩⟩ := pair.2.2.2
  exact ⟨a,b,z,c,l,d,r,line,cut,second,other,
    fun R base next => next i j C F x y (pick R base next) ij pt free,
    fun R base next => next i j C F a b (pick R base next) ij second other,
    yz,bc,two,four,pair,read _ left wl,read _ right wr⟩

#print axioms BYtJoint
#print axioms byt_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
