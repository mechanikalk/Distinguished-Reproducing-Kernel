import BLfNull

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

/-- A clear product with a pole has its other factor zero on
    the prime grid. The inverse supplied by the pole contains p. -/
theorem blf_divide (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (rm : ZRational Q e o m) (pole : BPoAt Q e o p p m)
    (mx : am_mul Q e o m x y) (cy : BPoClear Q e o p y) : BVNull Q e o p x := by
  obtain ⟨u,v,cu,pu,vm⟩ := bpo_invert w hp (.inl hp.1) rm pole
  obtain ⟨z,vy,_⟩ := am_total w (ad_axis w vm) y
  have zx := am_congr w (am_compose w vm mx vy) am_one_left am_refl am_refl
  exact blf_null w hp (bpo_multiple_mul w hp ⟨u,cu,pu⟩ cy (am_move w vy am_refl am_refl zx))

/-- Of the two ends of a chord through a pole and a clear point,
    the third abscissa is clear and the slope is a pole. -/
theorem blf_slope (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (chord : BCuChord Q e o A B u v x y z t m d)
    (pole : BPoAt Q e o p p u) (cx : BPoClear Q e o p x) :
    BPoClear Q e o p z ∧ BPoAt Q e o p p m := by
  have line := (bcu_lines w chord).1
  obtain ⟨pt,old,last,rm,_,_,_,_,l,r,ux,lz,mm⟩ := chord
  have clear : ¬ BPoAt Q e o p p x := fun hit =>
    bsim_pole w hp hA hB old hit (bpo_pair_ordinate w hp hA hB old cx)
  have cz := (bpo_either w hp last.1).resolve_left (by
    intro pz
    have ep : BPEven Q e o p p := ⟨e,.inl (count_one w),am_one_right w (cd_axis w hp.1)⟩
    have closed := bsim_closed w hp hA hB (.inl hp.1) ep
    have back := (bpo_back (C := BPoFamily Q e o A B p p) w line ⟨⟨t,last⟩,pz⟩).1
    exact clear (back _ closed (fun _ h => h) ⟨⟨v,pt⟩,pole⟩).2)
  refine ⟨cz,(bpo_either w hp rm).resolve_right ?_⟩
  intro cm
  have cu := bpo_sub w hp (bpo_sub w hp (bpo_mul w hp cm cm mm) cz lz) cx ux
  exact bsim_pole w hp hA hB pt pole (bpo_pair_ordinate w hp hA hB pt cu)

#print axioms blf_divide
#print axioms blf_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
