import BYsExtend
import BYsStart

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

/-- Start with C opposite the old translates of r. The true tangent
    cannot be in their union. Otherwise the union covers the free span. -/
theorem bys_base (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (free : BUFree Q e o A B C r)
    (tan : BCuChord Q e o A B r ρ r ρ t u a d)
    (form : BCuQuot Q e o A r r g) (pair : IntrinsicSum Q ρ ρ p)
    (law : am_mul Q e o a p g) :
    BYsPair Q e o A B C r (fun z => C z ∨ BYsNear Q e o A B C t z)
      (BYsNear Q e o A B C r) ∧ ¬ (C r ∨ BYsNear Q e o A B C t r) ∧
      ¬ C t ∧ ¬ SameRow Q r t := by
  let I := BYsNear Q e o A B C r
  let H := fun z => C z ∨ BYsNear Q e o A B C t z
  have ir : I r := .inl am_refl
  have ht : H t := .inr (.inl am_refl)
  have old : BYsArm Q e o A B C C := closed
  have right := bys_slice w hA hB closed ⟨ρ,tan.1⟩ free.1
  have both := bys_union old right
  have small := bys_small w closed (H' := C)
    (fun _ _ fresh cover => fresh.1 (cover _ bu_seed)) free.1
  have next : BYsCross Q e o A B r I H := by
    rintro x z near ⟨line,proper⟩
    exact (bys_start w hA hB mask nh closed free tan form pair law near line).elim
      (fun eq => (proper eq).elim) (fun yes => yes)
  have prev : BYsCross Q e o A B r C I :=
    fun x z cx edge => .inr ⟨x,cx,byr_rotate w edge.1⟩
  have miss : ¬ (C t ∨ I t) := by
    intro got
    apply bys_full w hA hB free both (fun _ c => .inl c) (.inr ir) small
    rintro x z (cx|ix) step
    · exact .inr (prev x z cx step)
    rcases next x z ix step with cz|near
    · exact .inl cz
    exact bys_include w (H' := fun z => C z ∨ I z) both got near
  have nt := fun (ct : C t) => miss (.inl ct)
  have far := fun (it : I t) => miss (.inr it)
  have left := bys_union old (bys_slice w hA hB closed ⟨u,tan.2.2.1⟩ nt)
  refine ⟨⟨left,right,fun _ cc => .inl (.inl cc),.inr ir,?_,next,
    t,r,ht,ir,nt,far,byr_rotate w (bcu_lines w tan).1,?_⟩,?_,nt,fun rt => far (.inl rt)⟩
  · intro x live fresh cover
    apply bys_small w closed small nt x live fresh
    intro z xz
    rcases cover z xz with (cz|tz)|iz
    · exact .inl (.inl cz)
    · exact .inr tz
    exact .inl (.inr iz)
  · rintro x z (cx|tx) step
    · exact .inl (prev x z cx step)
    exact .inr tx
  rintro (cr|tr)
  · exact free.1 cr
  exact far (bys_near_rev w tr)

#print axioms bys_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
