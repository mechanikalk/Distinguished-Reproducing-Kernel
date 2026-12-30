import BYzEqualBase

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

/-- The sum of the indicators is the count of the same cubic label
    on the ordinary scan. The chosen abscissa itself supplies a hit. -/
theorem byz_fiber (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e t)
    (read : BYzSum Q e o p (BYzEqual Q e o A p x) s) :
    rc_count Q e o s ∧ Within Q e o e s ∧ Within Q e o s t := by
  obtain ⟨a,xa⟩ := byz_cubic w hA hx
  let C := fun i => ∃ y, IntrinsicSum Q y e i ∧ BCvValue Q e o A o p y a
  have scan : ∃ j, CountRead Q e o C p s j := by
    refine read (fun n r => ∃ j, CountRead Q e o C n r j) ?_ ?_
    · exact fun _ _ no ro => ⟨o,count_read_start no ro am_refl⟩
    rintro l n r s hl ⟨j,prev⟩ ln step
    obtain ⟨_,v,⟨y,yn,b,c,xb,yc,eq⟩,rv⟩ :=
      step.resolve_right (fun miss => miss.1 (cd_zero w (rc_succ hl ln) am_refl))
    have ba := byz_cubic_same w am_refl xb xa
    have label := byz_equal_label (a:=a) w hp yc
    rcases eq with ⟨bc,ve⟩|⟨miss,vo⟩
    · obtain ⟨k,jn⟩ := (an_group w).reversible.toProbeSum.total j n
      have hit : C n := ⟨y,yn,label.mp (bcv_at_move w bc ba am_refl)⟩
      exact ⟨k,count_read_next hl prev ln
        (.inl ⟨hit,(ag_rows w am_refl ve am_refl).mp rv,jn⟩)⟩
    have absent : ¬ C n := by
      rintro ⟨z,zn,za⟩
      have ya := bcv_value_move w za (rc_injective w zn yn am_refl) am_refl
      exact miss (bcv_at_move w (label.mpr ya) (am_rev ba) am_refl)
    exact ⟨j,count_read_next hl prev ln (.inr ⟨absent,(rc_add_zero w vo).mp rv,am_refl⟩)⟩
  obtain ⟨j,grid⟩ := scan
  have row : BCvRow Q e o p C (fun y => BCvValue Q e o A o p y a) := by
    intro i y _ _ yi
    exact ⟨fun ⟨_,zi,za⟩ => bcv_value_move w za (rc_injective w zi yi am_refl) am_refl,
      fun ya => ⟨y,yi,ya⟩⟩
  have hs := (count_read_counts w grid).2.1
  obtain ⟨i,xi⟩ := (an_group w).reversible.toProbeSum.total x e
  have self := (byz_equal_label (a:=a) w hp xa).mp (bv_equal w hp am_refl)
  have live := bcv_live w grid (rc_succ hx xi) (roc_live w hx xi) (bcv_less w xp xi)
    (fun _ iz => ⟨x,(ag_rows w am_refl am_refl iz).mp xi,self⟩)
  exact ⟨hs,be_pos w hs live,bcv_at_most_three w hp hA row grid two three⟩

#print axioms byz_fiber
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
