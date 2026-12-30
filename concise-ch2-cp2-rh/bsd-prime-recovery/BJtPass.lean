import BJtLaw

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

theorem bjt_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (law : BJtLaw Q e o p a F G) :
    BJtLaw Q e o p a (BODiv Q e o F) (BODiv Q e o G) := by
  obtain ⟨U,V,left,right,scale,times,add⟩ := bjt_sum w data hp ha law
  intro n x y z hn nn nx ny nz
  have col := bk_stride w data hp.1 hp.2.1
  obtain ⟨u,nu⟩ := (bo_repeat_data w left).1 n hn nn
  obtain ⟨v,nv⟩ := (bo_repeat_data w right).1 n hn nn
  obtain ⟨r,nr⟩ := (bo_repeat_data w col).1 n hn nn
  exact ⟨u,v,bsl_pass w data left (am_star_axis w (whole_real w ha)) scale hn nn nx nu,
    am_move w (bsl_pass w col right (cd_axis w hp.1) times hn nn nr nv) am_refl
      (be_scan_stride w data hp.1 hp.2.1 n r y hn nn nr ny) am_refl,
    bpg_div_add w out right left add n z v u hn nn nz nv nu⟩

theorem bjt_total (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (law : BJtLaw Q e o p a F G) :
    ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      BOTotal Q e o F n x → BKAt Q e o F n p y → BOTotal Q e o G n z →
      ∃ u v, am_mul Q e o a x u ∧ am_mul Q e o p y v ∧ IntrinsicSum Q z v u := by
  obtain ⟨U,V,left,right,scale,times,add⟩ := bjt_sum w data hp ha law
  intro n x y z hn nn nx ny nz
  obtain ⟨u,nu⟩ := (bo_sum_data w (bo_sum_data w left)).1 n hn nn
  obtain ⟨v,nv⟩ := (bo_sum_data w (bo_sum_data w right)).1 n hn nn
  exact ⟨u,v,bsl_total w left (am_star_axis w (whole_real w ha)) scale nx nu,
    bsl_total w right (cd_axis w hp.1) times ny nv,
    bpg_total_add w out right left add n z v u hn nz nv nu⟩

/-- The column equation commutes with every pass, including depth zero. -/
theorem bjt_walk (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) (law : BJtLaw Q e o p a F G)
    (path : BORepeat Q e o F i H) :
    ∃ I, BORepeat Q e o G i I ∧ BJtLaw Q e o p a H I := by
  refine (path (fun j R => BOData Q e o R ∧ ∃ S, BORepeat Q e o G j S ∧ BJtLaw Q e o p a R S)
    (fun _ jo => ⟨data,G,bo_begin jo,law⟩) ?_).2
  rintro _ _ _ ⟨src,S,old,rel⟩ step
  exact ⟨bo_repeat_data w src,_,bo_more old step,
    bjt_pass w src (bo_layer w out old).2 hp ha rel⟩

#print axioms bjt_pass
#print axioms bjt_total
#print axioms bjt_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
