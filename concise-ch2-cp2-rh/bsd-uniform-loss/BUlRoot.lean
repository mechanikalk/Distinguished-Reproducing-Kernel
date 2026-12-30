import BQtReturn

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

/-- The divisibility test recovers the original input n from the
    observed index m. Only count rows and the existing powers occur. -/
def BUlRoot (Q : X → X → Prop) (e o q n m : X) : Prop :=
  rc_count Q e o n ∧ ¬ SameRow Q n o ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧
  (∃ u, rpow_at Q e o n q u ∧ CountDvd Q e o m u) ∧
  ∀ x y, rc_count Q e o x → ¬ SameRow Q x o → rpow_at Q e o x q y →
    CountDvd Q e o m y → CountDvd Q e o n x

theorem bul_unique (w : rw_marked Q e o f M D P)
    (l : BUlRoot Q e o q n m) (r : BUlRoot Q e o q i j)
    (eq : SameRow Q m j) : SameRow Q n i := by
  obtain ⟨hn,nn,_,_,⟨u,nu,mu⟩,least⟩ := l
  obtain ⟨hi,ni,_,_,⟨v,iv,jv⟩,other⟩ := r
  exact cd_antisymm w (least i v hi ni iv (cd_move w jv (am_rev eq) am_refl))
    (other n u hn nn nu (cd_move w mu eq am_refl))

theorem bul_factor (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nq : rpow_at Q e o n q m)
    (hp : CountPrime Q e o p) (pm : CountDvd Q e o p m) :
    CountDvd Q e o p n := by
  refine rpow_induct nq (fun _ m => CountDvd Q e o p m → CountDvd Q e o p n)
    ?_ ?_ pm
  · exact fun _ _ _ me hit => (bp_odd_one w hp (bhc_signed (cd_move w hit am_refl me))).elim
  intro _ _ _ _ prev ih _ prod hit
  exact (count_euclid w hp hn (bmo_count w hn prev) prod hit).elim (fun h => h) ih

theorem bul_join (w : rw_marked Q e o f M D P)
    (left : BUlRoot Q e o q a b) (right : BUlRoot Q e o q c d)
    (ac : am_mul Q e o a c n) (bd : am_mul Q e o b d m)
    (cop : CountCoprime Q e o a c) : BUlRoot Q e o q n m := by
  obtain ⟨ha,na,hb,nb,⟨u,au,i,hi,bi⟩,first⟩ := left
  obtain ⟨hc,nc,hd,nd,⟨v,cv,j,hj,dj⟩,second⟩ := right
  obtain ⟨t,_,uv⟩ := cd_mul w (bmo_count w ha au) (bmo_count w hc cv)
  obtain ⟨r,hr,ij⟩ := cd_mul w hi hj
  refine ⟨count_mul w ha hc ac,aq_live w ac na nc,count_mul w hb hd bd,
    aq_live w bd nb nd,⟨t,(rpow_product w ac au cv).mpr uv,r,hr,aq_quad w bi dj bd ij uv⟩,?_⟩
  intro x y hx nx xy my
  exact crt_product_dvd w ha hc ac cop
    (first x y hx nx xy (cd_trans w ⟨d,hd,bd⟩ my))
    (second x y hx nx xy (cd_trans w ⟨b,hb,aq_comm w bd (cd_axis w hd)⟩ my))

theorem bul_tally (w : rw_marked Q e o f M D P)
    (tx : CountMultiplicity Q e o p x j) (xy : rpow_at Q e o x q y)
    (qj : am_mul Q e o q j l) : CountMultiplicity Q e o p y l := by
  have hj := tally_output w (hit_weight w p) tx
  refine rpow_induct xy (fun i a => ∀ b, am_mul Q e o i j b →
    CountMultiplicity Q e o p a b) ?_ ?_ l qj
  · exact fun _ _ io ae _ ij => tally_start ae ((am_zero w ij).mpr (.inl io))
  intro i k a c prev ih ik xa b kj
  obtain ⟨d,_,ij⟩ := cd_mul w (rpow_count prev) hj
  exact tally_product w tx (ih d ij) xa (an_swap w (ad_right w (an_group w) ik ij am_one_left kj))

#print axioms BUlRoot
#print axioms bul_unique
#print axioms bul_factor
#print axioms bul_join
#print axioms bul_tally
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
