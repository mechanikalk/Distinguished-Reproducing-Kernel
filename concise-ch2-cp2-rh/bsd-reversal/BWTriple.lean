import BWCover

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- A failed return at each of the three positions obstructs
    generation by the anchor and any one seed. -/
def BWThree (Q : X → X → Prop) (e o d c j k A J x U y V z Y : X) : Prop :=
  ¬ BWCover Q e o d c j k A J x U ∧ ¬ BWCover Q e o d c j k A J y V ∧
    ¬ BWCover Q e o d c j k A J z Y

def BWTriple (Q : X → X → Prop) (e o q d c W j k A J : X) : Prop :=
  (∀ x y r, BJPoint Q e o c x y → IntrinsicSum Q x d r → ¬ SameRow Q r o →
    (BWCover Q e o d c j k A J x y ↔ BNBase Q e o q r)) ∧
  ∀ x U y V z Y r s t, BJPoint Q e o c x U → BJPoint Q e o c y V → BJPoint Q e o c z Y →
    BJThird Q e o d x U y V z → IntrinsicSum Q x d r → IntrinsicSum Q y d s →
    IntrinsicSum Q z d t → ¬ SameRow Q r o → ¬ SameRow Q s o → ¬ SameRow Q t o →
    (∀ b, am_mul Q e o r s b → (BNBase Q e o q b ↔ BWCover Q e o d c j k A J z Y)) ∧
    (BNDistinct Q e o q r s ↔ BWThree Q e o d c j k A J x U y V z Y) ∧
    (BWThree Q e o d c j k A J x U y V z Y → BNSeparate Q e o d c W x U y V)

theorem bw_triple (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : ZRational Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o)
    (law : BWArithmetic Q e o n q a j k d c u A J E F)
    (Wd : IntrinsicSum Q W d o) (nW : ¬ SameRow Q W o)
    (old : BNFamily Q e o i p n q N d c W u) :
    BWTriple Q e o q d c W j k A J := by
  have cover := fun x y r pt xr nr => bw_cover (x:=x) (y:=y) (R:=r)
    w two en nn jn hd cube qd Ad aa he jf hJ nJ law pt xr nr
  refine ⟨cover,?_⟩
  intro x U y V z Y r s t pt other out third xr ys zt nr ns nt
  have left := cover x U r pt xr nr
  have right := cover y V s other ys ns
  have last := cover z Y t out zt nt
  have observe := fun b rs => (bw_product (b:=b) w two en Wd old.1 nW pt other out third
    xr ys zt nr ns nt rs).trans last.symm
  have test : BNDistinct Q e o q r s ↔ BWThree Q e o d c j k A J x U y V z Y := by
    constructor
    · rintro ⟨_,_,l,r,b,rs,no⟩
      exact ⟨fun h => l (left.mp h),fun h => r (right.mp h),fun h => no ((observe b rs).mpr h)⟩
    rintro ⟨l,f,g⟩
    obtain ⟨b,rs,_⟩ := am_total w (zr_axis w (zr_add w pt.1 hd xr)) s
    exact ⟨nr,ns,fun h => l (left.mpr h),fun h => f (right.mpr h),b,rs,
      fun h => g ((observe b rs).mp h)⟩
  exact ⟨observe,test,fun h => old.2.1 x U y V r s pt other xr ys (test.mpr h)⟩

#print axioms BWThree
#print axioms BWTriple
#print axioms bw_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
