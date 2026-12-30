import BIcReturn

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

/-- Read the given row once at n and once at n/p, with a blank
    second reading off the multiples. The result is determined by
    the prime column equation z + p y = a x. -/
def BJtLaw (Q : X → X → Prop) (e o p a : X) (F G : X → X → Prop) : Prop :=
  ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
    F n x → BKStride Q e o F p n y → G n z →
      ∃ u v, am_mul Q e o a x u ∧ am_mul Q e o p y v ∧ IntrinsicSum Q z v u

theorem bjt_scale (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ha : Whole Q e o a) :
    ∃ G, BOData Q e o G ∧ ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → am_mul Q e o a x y := by
  refine ⟨fun n y => ∃ x, F n x ∧ am_mul Q e o a x y,⟨?_,?_,?_⟩,?_⟩
  · intro n hn nn
    obtain ⟨x,fx⟩ := data.1 n hn nn
    obtain ⟨y,ax,_⟩ := am_total w (am_star_axis w (whole_real w ha)) x
    exact ⟨y,x,fx,ax⟩
  · rintro n y hn nn ⟨x,fx,ax⟩
    exact whole_mul w ha (data.2.1 n x hn nn fx) ax
  · rintro n m y z hn nn nm ⟨x,fx,ax⟩ ⟨u,fu,au⟩
    exact am_congr w ax au am_refl (data.2.2 n m x u hn nn nm fx fu)
  rintro n x y hn nn fx ⟨u,fu,au⟩
  exact am_move w au am_refl (data.2.2 n n u x hn nn am_refl fu fx) am_refl

theorem bjt_supply (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : CountPrime Q e o p) (ha : Whole Q e o a) :
    ∃ G, BOData Q e o G ∧ BJtLaw Q e o p a F G := by
  have col := bk_stride w data hp.1 hp.2.1
  obtain ⟨U,left,scale⟩ := bjt_scale w data ha
  obtain ⟨V,right,times⟩ := bjt_scale w col (.inl hp.1)
  refine ⟨fun n z => ∃ u v, U n u ∧ V n v ∧ IntrinsicSum Q z v u,⟨?_,?_,?_⟩,?_⟩
  · intro n hn nn
    obtain ⟨u,nu⟩ := left.1 n hn nn
    obtain ⟨v,nv⟩ := right.1 n hn nn
    obtain ⟨z,vz⟩ := (an_group w).reversible.onto v u
    exact ⟨z,u,v,nu,nv,an_swap w vz⟩
  · rintro n z hn nn ⟨u,v,nu,nv,zv⟩
    exact bpo_diff w (left.2.1 n u hn nn nu) (right.2.1 n v hn nn nv) zv
  · rintro n m z t hn nn nm ⟨u,v,nu,nv,zv⟩ ⟨x,y,mx,my,ty⟩
    exact (an_group w).cancel (an_swap w ((ag_rows w am_refl
      (right.2.2 n m v y hn nn nm nv my) am_refl).mp zv)) (an_swap w ty)
      (left.2.2 n m u x hn nn nm nu mx)
  rintro n x y z hn nn nx ny ⟨u,v,nu,nv,zv⟩
  exact ⟨u,v,scale n x u hn nn nx nu,times n y v hn nn ny nv,zv⟩

theorem bjt_sum (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : CountPrime Q e o p) (ha : Whole Q e o a)
    (law : BJtLaw Q e o p a F G) :
    ∃ U V, BOData Q e o U ∧ BOData Q e o V ∧
      (∀ n x u, rc_count Q e o n → ¬ SameRow Q n o → F n x → U n u → am_mul Q e o a x u) ∧
      (∀ n y v, rc_count Q e o n → ¬ SameRow Q n o → BKStride Q e o F p n y → V n v → am_mul Q e o p y v) ∧
      ∀ n z v u, rc_count Q e o n → ¬ SameRow Q n o → G n z → V n v → U n u → IntrinsicSum Q z v u := by
  have col := bk_stride w data hp.1 hp.2.1
  obtain ⟨U,left,scale⟩ := bjt_scale w data ha
  obtain ⟨V,right,times⟩ := bjt_scale w col (.inl hp.1)
  refine ⟨U,V,left,right,scale,times,?_⟩
  intro n z v u hn nn nz nv nu
  obtain ⟨x,nx⟩ := data.1 n hn nn
  obtain ⟨y,ny⟩ := col.1 n hn nn
  obtain ⟨_,_,ax,py,add⟩ := law n x y z hn nn nx ny nz
  exact (ag_rows w am_refl (am_congr w py (times n y v hn nn ny nv) am_refl am_refl)
    (am_congr w ax (scale n x u hn nn nx nu) am_refl am_refl)).mp add

#print axioms BJtLaw
#print axioms bjt_scale
#print axioms bjt_supply
#print axioms bjt_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
