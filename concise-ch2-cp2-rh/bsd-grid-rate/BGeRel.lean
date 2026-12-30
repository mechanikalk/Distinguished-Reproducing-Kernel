import BGeRows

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

/-- Read H + v G = u F pointwise. -/
def BGeRel (Q : X → X → Prop) (e o u v : X) (F G H : X → X → Prop) : Prop :=
  ∀ n x y z a b, rc_count Q e o n → ¬ SameRow Q n o →
    F n x → G n y → H n z → am_mul Q e o u x a → am_mul Q e o v y b →
      IntrinsicSum Q z b a

theorem bge_rel (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) :
    ∃ H, BOData Q e o H ∧ BGeRel Q e o u v F G H := by
  obtain ⟨R,left,mul⟩ := bge_mul w data (.inl hu)
  obtain ⟨S,right,fac⟩ := bge_mul w out (.inl hv)
  obtain ⟨H,src,add⟩ := bge_sub w left right
  refine ⟨H,src,?_⟩
  intro n x y z a b hn nn nx ny nz ux vy
  obtain ⟨r,nr⟩ := left.1 n hn nn
  obtain ⟨s,ns⟩ := right.1 n hn nn
  exact (ag_rows w am_refl (am_congr w (fac n y s hn nn ny ns) vy am_refl am_refl)
    (am_congr w (mul n x r hn nn nx nr) ux am_refl am_refl)).mp
    (add n z s r hn nn nz ns nr)

theorem bge_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (src : BOData Q e o H)
    (hp : CountPrime Q e o p) (rel : BGeRel Q e o u v F G H) :
    BGeRel Q e o u v (BKStride Q e o F p) (BKStride Q e o G p) (BKStride Q e o H p) := by
  intro n x y z a b hn nn nx ny nz ux vy
  rcases cd_decide w hp.1 hn with ⟨d,hd,pd⟩|miss
  · have nd : ¬ SameRow Q d o := fun eq => nn ((am_zero w pd).mpr (.inr eq))
    have get : ∀ R, BOData Q e o R → ∀ x, BKStride Q e o R p n x → ∃ t, R d t ∧ SameRow Q t x := by
      intro R rd x obs
      obtain ⟨t,dt⟩ := rd.1 d hd nd
      exact ⟨t,dt,(bk_stride w rd hp.1 hp.2.1).2.2 n n t x hn nn am_refl
        (.inl ⟨d,hd,pd,dt⟩) obs⟩
    obtain ⟨r,dr,rx⟩ := get F data x nx
    obtain ⟨s,ds,sy⟩ := get G out y ny
    obtain ⟨t,dt,tz⟩ := get H src z nz
    exact (ag_rows w tz am_refl am_refl).mp (rel d r s t a b hd nd dr ds dt
      (am_move w ux am_refl (am_rev rx) am_refl) (am_move w vy am_refl (am_rev sy) am_refl))
  have get : ∀ R x, BKStride Q e o R p n x → SameRow Q x o :=
    fun _ _ hit => (hit.resolve_left (fun ⟨d,hd,pd,_⟩ => miss ⟨d,hd,pd⟩)).2
  exact (rc_add_zero w ((am_zero w vy).mpr (.inr (get G y ny)))).mpr
    (am_trans (get H z nz) (am_rev ((am_zero w ux).mpr (.inr (get F x nx)))))

#print axioms BGeRel
#print axioms bge_rel
#print axioms bge_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
