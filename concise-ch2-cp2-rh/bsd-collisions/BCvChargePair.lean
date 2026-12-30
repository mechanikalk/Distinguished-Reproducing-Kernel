import BCvChargeCells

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

/-- Two opposite cells and a second cell in the first column contribute
    at least three distinct grid positions. -/
theorem bcv_charge_fork (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (table : BCvTable Q e o p m C R)
    (grid : CountRead Q e o C m c k) (two : IntrinsicSum Q e e u)
    (three : IntrinsicSum Q u e v)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p) (zp : Smaller Q e o z p)
    (xy : ¬ SameRow Q x y) (zy : ¬ SameRow Q z y)
    (a : R x y) (b : R y x) (d : R x z) : Within Q e o v c := by
  obtain ⟨_,A,ha⟩ := bcv_charge_cell w hp sq table hx hy xp yp a
  obtain ⟨_,B,hb⟩ := bcv_charge_cell w hp sq table hy hx yp xp b
  obtain ⟨_,D',hd⟩ := bcv_charge_cell w hp sq table hx hz xp zp d
  obtain ⟨_,r,_,low,rest,sum⟩ := bcv_charge_three w grid two three ha hb hd
    (fun eq => xy (bq_cell_unique w hp.1 A B eq).1)
    (fun eq => zy (am_rev (bq_cell_unique w hp.1 A D' eq).2))
    (fun eq => xy (am_rev (bq_cell_unique w hp.1 B D' eq).1))
  exact within_trans w low ⟨r,(count_read_counts w rest).2.1,sum⟩

/-- The completion of the cubic determines the extra hit. It may
    coincide with one of the two abscissas, giving a diagonal cell. -/
theorem bcv_charge_pair (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (sq : am_mul Q e o p p m)
    (table : BCvTable Q e o p m H' (fun x y =>
      BCvValue Q e o A B p x t ∧ BCvPair Q e o A p x y))
    (grid : CountRead Q e o H' m c k) (two : IntrinsicSum Q e e u)
    (three : IntrinsicSum Q u e v)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p)
    (xt : BCvValue Q e o A B p x t) (yt : BCvValue Q e o A B p y t)
    (xy : ¬ SameRow Q x y) : Within Q e o v c := by
  have yx : ¬ SameRow Q y x := fun eq => xy (am_rev eq)
  obtain ⟨a,extra⟩ := bcv_third w hp hA hB hx hy xp yp xt yt xy
  have b := (bcv_third w hp hA hB hy hx yp xp yt xt yx).1
  rcases extra with xx|yy|⟨z,hz,zp,zt,zx,zy⟩
  · exact bcv_charge_fork w hp sq table grid two three hx hy hx xp yp xp xy xy
      ⟨xt,a⟩ ⟨yt,b⟩ ⟨xt,xx⟩
  · exact bcv_charge_fork w hp sq table grid two three hy hx hy yp xp yp yx yx
      ⟨yt,b⟩ ⟨xt,a⟩ ⟨yt,yy⟩
  have d := (bcv_third w hp hA hB hx hz xp zp xt zt (fun eq => zx (am_rev eq))).1
  exact bcv_charge_fork w hp sq table grid two three hx hy hz xp yp zp xy zy
    ⟨xt,a⟩ ⟨yt,b⟩ ⟨xt,d⟩

#print axioms bcv_charge_fork
#print axioms bcv_charge_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
