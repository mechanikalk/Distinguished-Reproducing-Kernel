import BSrWalk
import BSrSize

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

/-- The test on all intermediate spans supplies an actual BUFree step.
    Recover both list sizes separately from the class partitions. -/
theorem bsr_count (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m)
    (walk : BSrWalk Q e o A B t m i C s r T U) :
    BUChain Q e o A B i C ∧ BCuList Q e o A B s T ∧ BCuList Q e o A B r U ∧
      (∀ u v, U u v → T u v) ∧ (∀ u v, T u v → C u ∧ BSrPoles Q e o A B t u) ∧
      ∀ x y, IntrinsicSum Q s e x → IntrinsicSum Q r e y →
        rpow_at Q e o t i x ∧ rpow_at Q e o m i y := by
  refine walk (fun i C s r T U =>
    BUChain Q e o A B i C ∧ BCuList Q e o A B s T ∧ BCuList Q e o A B r U ∧
      (∀ u v, U u v → T u v) ∧ (∀ u v, T u v → C u ∧ BSrPoles Q e o A B t u) ∧
      ∀ x y, IntrinsicSum Q s e x → IntrinsicSum Q r e y →
        rpow_at Q e o t i x ∧ rpow_at Q e o m i y) ?_ ?_
  · intro i io
    refine ⟨bu_begin io,bcu_empty am_refl,bcu_empty am_refl,fun _ _ hit => hit,
      fun _ _ hit => hit.elim,?_⟩
    intro x y sx ry
    exact ⟨(rpow_zero_iff w (cd_axis w ht) io).mpr (am_rev ((rc_add_zero w am_refl).mp (an_swap w sx))),
      (rpow_zero_iff w (cd_axis w hm) io).mpr (am_rev ((rc_add_zero w am_refl).mp (an_swap w ry)))⟩
  rintro i j C x a b T U s r R V ⟨chain,path,small,subset,inside,pow⟩ ij pt miss level all
  have free : BUFree Q e o A B C x := by
    refine ⟨miss,?_⟩
    intro y xy cy
    obtain ⟨_,_,_,_,part⟩ := all y xy cy
    exact bsr_drop part
  obtain ⟨k,l,d,g,I,J,kt,lm,ad,bg,reps,order,list,sub,big,little,prior,keep,inc,atR,
    blocks,parts,_⟩ := level
  refine ⟨bu_more chain ij pt free,big,little,inc,atR,?_⟩
  intro n p sn rp
  obtain ⟨td,mg⟩ := pow d g ad bg
  have old := (bu_closed w chain).2
  exact ⟨rpow_succ td ij (bsr_size w hA hB old path (fun u v uv => (inside u v uv).1)
    ad reps order kt big sn prior blocks),
    rpow_succ mg ij (bsr_size w hA hB old small (fun u v uv => (inside u v (subset u v uv)).1)
      bg list (fun u v z q uv zq => order u v z q (sub u v uv) (sub z q zq)) lm little rp keep parts)⟩

#print axioms bsr_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
