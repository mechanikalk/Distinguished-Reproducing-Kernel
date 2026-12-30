import BSrCount
import BSrNest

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
variable {E₀ : X → Prop}

theorem bsr_poles (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) :
    BUClosed Q e o A B (BSrPoles Q e o A B t) := by
  refine ⟨fun _ hz => hz.1,fun _ _ hz zu => ⟨bu_live_move w hz.1 zu,
    fun p hp pa => bpo_move w (hz.2 p hp pa) zu⟩,?_⟩
  intro u v z eu ev line
  refine ⟨(bu_live_closed w).2.2 u v z eu.1 ev.1 line,?_⟩
  intro p hp pa
  have ep : BPEven Q e o p p := ⟨e,.inl (count_one w),am_one_right w (cd_axis w hp.1)⟩
  exact ((bsim_closed w hp hA hB (.inl hp.1) ep).2.2 u v z
    ⟨eu.1,eu.2 p hp pa⟩ ⟨ev.1,ev.2 p hp pa⟩ line).2

/-- Both lists are made inside each original extension, without
    replacing the span used as the base of the next step. -/
theorem bsr_build (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ke : ¬ SameRow Q k e)
    (kt : IntrinsicSum Q k e t) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (le : Within Q e o m t) (chain : BUChain Q e o A B i C) :
    ∃ s r T U, BSrWalk Q e o A B t m i C s r T U := by
  have ht := rc_succ hk kt
  have nt := roc_live w hk kt
  obtain ⟨l,hl,lm⟩ := (rc_cases hm).resolve_left nm
  have poles : BUClosed Q e o A B (BSrPoles Q e o A B t) := bsr_poles w hA hB
  refine chain (fun i C => ∃ s r T U, BSrWalk Q e o A B t m i C s r T U) ?_ ?_
  · exact fun i io => ⟨o,o,fun _ _ => False,fun _ _ => False,fun _ start _ => start i io⟩
  rintro i j C x ⟨a,b,T,U,prev⟩ ij pt free
  obtain ⟨last,path,small,subset,inside,_⟩ := bsr_count w hA hB ht hm prev
  have old := (bu_closed w last).2
  have supply : ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
      ∃ z, BSrPoles Q e o A B t z ∧ BUSpan Q e o A B C u z ∧ BUFree Q e o A B C z := by
    intro u live fresh
    obtain ⟨z,hz,all,uz,fz⟩ := bsim_meet w hA hB mask nh old ht nt u live fresh
    exact ⟨z,⟨hz,all⟩,uz,fz⟩
  obtain ⟨d,ad⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨g,bg⟩ := (an_group w).reversible.toProbeSum.total b e
  obtain ⟨n,_,tn⟩ := cd_mul w ht (rc_succ (bsg_length path) ad)
  obtain ⟨p,_,mp⟩ := cd_mul w hm (rc_succ (bsg_length small) bg)
  have all : ∀ y, BUSpan Q e o A B C x y → ¬ C y →
      ∃ s r R V, BSrLevel Q e o A B t m C y a b T U s r R V := by
    intro y xy cy
    obtain ⟨I,R,s,reps,order,big,_,base,inc,blocks,pair,copies⟩ :=
      bsr_grow w hA hB mask nh old poles supply path inside
        ((bu_span w old pt).1 y xy) (bu_replace free xy cy) hk kt ad tn
    obtain ⟨V,r,little,_,prior,sub,J,list,subI,parts,sides⟩ :=
      bsr_nest w hA hB mask nh old small (fun u v uv => (inside u v (subset u v uv)).1)
        subset big base reps order blocks copies hl (be_skip w lm kt le) lm bg mp
    exact ⟨s,r,R,V,k,l,d,g,I,J,kt,lm,ad,bg,reps,order,list,subI,big,little,base,prior,sub,inc,
      blocks,parts,pair nk ke,copies,sides⟩
  obtain ⟨s,r,R,V,level⟩ := all x bu_seed free.1
  exact ⟨s,r,R,V,fun W start step =>
    step i j C x a b T U s r R V (prev W start step) ij pt free.1 level all⟩

#print axioms bsr_poles
#print axioms bsr_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
