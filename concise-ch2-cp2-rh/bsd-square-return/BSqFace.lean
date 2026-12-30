import BSqPosition
import BSqPoints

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

/-- Test every list in every box admitted by this prime. For two
    fresh insertions compare the surviving position sums. -/
def BSqFace (Q : X → X → Prop) (e o A B m q v p n : X) (G : X → X → Prop) : Prop :=
  ∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r → BCeWide Q e o r p →
  ∀ k F, rc_count Q e o k → BCeList Q e o r k F →
    (∀ s, BSqAt Q e o A B m q v k p n s F G ↔
      (∀ x y, F x y → BUPoint Q e o A B x y) ∧ ∃ a, BARead Q e o A B p F a s) ∧
    ((∃ s, BSqAt Q e o A B m q v k p n s F G) ↔ ∀ x y, F x y → BUPoint Q e o A B x y) ∧
    ∀ l x y a b s t, IntrinsicSum Q k e l →
      BCeIn Q e o r x y → BCeIn Q e o r a b → BCuFresh Q F x y → BCuFresh Q F a b →
      BSqAt Q e o A B m q v l p n s (BVInsert Q F x y) G →
      BSqAt Q e o A B m q v l p n t (BVInsert Q F a b) G →
        (SameRow Q s t ↔ SameRow Q x a ∧ SameRow Q y b)

theorem bsq_face (w : rw_marked Q e o f M D P)
    (mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (grid : BUCount Q e o A B p N) (Nq : am_mul Q e o N q u)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pass : BSqCheck Q e o m v u n
      (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G))) :
    BSqFace Q e o A B m q v p n G := by
  intro r hr ar br wide k F hk list
  have test := fun s => bsq_points (s := s) w hr ar br mask path ij eight hp wide hf fe fy pv grid Nq hn nn pass hk list
  obtain ⟨a₀,s₀,base⟩ := bsq_base w hr ar br hp wide list
  refine ⟨test,⟨?_,fun points => ⟨s₀,(test s₀).mpr ⟨points,a₀,base⟩⟩⟩,?_⟩
  · rintro ⟨s,obs⟩
    exact ((test s).mp obs).1
  intro l x y a b s t kl first second fresh new left right
  have xl : BCeList Q e o r l (BVInsert Q F x y) :=
    fun R init step => step k l F x y (list R init step) kl first fresh
  have al : BCeList Q e o r l (BVInsert Q F a b) :=
    fun R init step => step k l F a b (list R init step) kl second new
  obtain ⟨pts,_,read⟩ := (bsq_points w hr ar br mask path ij eight hp wide hf fe fy pv grid Nq hn nn pass (rc_succ hk kl) xl).mp left
  obtain ⟨all,_,other⟩ := (bsq_points w hr ar br mask path ij eight hp wide hf fe fy pv grid Nq hn nn pass (rc_succ hk kl) al).mp right
  exact (bsq_position w hr ar br hp wide list first second
    (pts x y (.inr ⟨am_refl,am_refl⟩)) fresh (all a b (.inr ⟨am_refl,am_refl⟩)) new
    base read other).2

#print axioms BSqFace
#print axioms bsq_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
