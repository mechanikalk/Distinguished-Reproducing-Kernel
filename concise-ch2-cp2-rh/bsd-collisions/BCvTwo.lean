import BCvIndex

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

/-- Each ordinate label occurs at most twice. Use the existing square
    comparison at abscissa zero with the label as constant term. -/
theorem bcv_two (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : Whole Q e o t)
    (ys : BCvRow Q e o p C (fun y => BCvRoot Q e o p y t))
    (right : CountRead Q e o C p b j) (two : IntrinsicSum Q e e u) :
    Within Q e o b u := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ho : rc_count Q e o o := rc_null am_refl
  have mul := am_zero_right w (cd_axis w ho)
  have xt : BCvValue Q e o o t p o t :=
    ⟨o,o,o,t,⟨o,mul,mul⟩,mul,(zero o).2,(zero t).1,bv_equal w hp am_refl⟩
  have row : ∀ i, BQSeen Q e o C p i → ∃ y, rc_count Q e o y ∧
      Smaller Q e o y p ∧ IntrinsicSum Q y e i ∧ BUProbe Q e o o t p o y := by
    intro i hi
    obtain ⟨y,hy,yi⟩ := (rc_cases hi.1).resolve_left hi.2.1
    have yp := bh_up w ⟨e,count_one w,am_one_live w,yi⟩ hi.2.2.1
    exact ⟨y,hy,yp,yi,(bcv_probe w hp (.inl ho) ht ho hy xt).mpr
      ((ys i y hy yp yi).mp hi.2.2.2)⟩
  refine (bq_few w two right ?_).1
  intro i j k hi hj hk ij ik jk
  obtain ⟨x,hx,xp,xi,px⟩ := row i hi
  obtain ⟨y,hy,yp,yj,py⟩ := row j hj
  obtain ⟨z,hz,zp,zk,pz⟩ := row k hk
  have xy := (bl_bound_roots w (.inl ho) ht hp ho hx hy xp yp px py).resolve_left
    (fun eq => ij (grp.single ((ag_rows w eq am_refl am_refl).mp xi) yj))
  have xz := (bl_bound_roots w (.inl ho) ht hp ho hx hz xp zp px pz).resolve_left
    (fun eq => ik (grp.single ((ag_rows w eq am_refl am_refl).mp xi) zk))
  exact jk (grp.single ((ag_rows w (grp.cancel xy xz am_refl) am_refl am_refl).mp yj) zk)

#print axioms bcv_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
