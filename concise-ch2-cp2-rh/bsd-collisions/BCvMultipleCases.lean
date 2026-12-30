import BCvMultiple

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

/-- Read the final two or three abscissas directly from the scan.
    Any earlier hit would give a forbidden fourth representative. -/
theorem bcv_multiple_cases (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (xs : BCvRow Q e o p C (fun x => BCvValue Q e o A B p x t))
    (left : CountRead Q e o C p a i) (two : IntrinsicSum Q e e u)
    (three : IntrinsicSum Q u e v) :
    Within Q e o a e ∨ ∃ x y, rc_count Q e o x ∧ rc_count Q e o y ∧
      Smaller Q e o x p ∧ Smaller Q e o y p ∧ BCvValue Q e o A B p x t ∧
      BCvValue Q e o A B p y t ∧ ¬ SameRow Q x y ∧
      (SameRow Q a u ∨ ∃ z, rc_count Q e o z ∧ Smaller Q e o z p ∧
        BCvValue Q e o A B p z t ∧ ¬ SameRow Q x z ∧ ¬ SameRow Q y z ∧ SameRow Q a v) := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have first {j k : X} (jo : SameRow Q j o) (jk : IntrinsicSum Q j e k) : SameRow Q k e :=
    am_rev ((rc_add_zero w jo).mp (an_swap w jk))
  have below {j k r : X} (jk : IntrinsicSum Q j e k) (kr : Within Q e o k r) :
      Smaller Q e o j r := bh_up w ⟨e,count_one w,am_one_live w,jk⟩ kr
  have bh_within {j r : X} (jr : Smaller Q e o j r) : Within Q e o j r := by
    obtain ⟨d,hd,_,jd⟩ := jr
    exact ⟨d,hd,jd⟩
  have ne {j r : X} (jr : Smaller Q e o j r) : ¬ SameRow Q r j :=
    fun rj => read_no_back w jr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr rj⟩
  rcases bcv_multiple_last w left with ao|⟨x,j,b,_,scanX,ba,xj,cj,jp⟩
  · exact .inl ⟨e,count_one w,(ag_rows w (am_rev ao) am_refl am_refl).mp (zero e).1⟩
  rcases bcv_multiple_last w scanX with bo|⟨y,k,d,_,scanY,db,yk,ck,kx⟩
  · exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (first bo ba)⟩
  have hx := (count_read_counts w scanX).1
  have hy := (count_read_counts w scanY).1
  have xp := below xj jp
  have yx := below yk kx
  have yp := bh_up w yx (bh_within xp)
  have xt := (xs j x hx xp xj).mp cj
  have yt := (xs k y hy yp yk).mp ck
  refine .inr ⟨x,y,hx,hy,xp,yp,xt,yt,ne yx,?_⟩
  rcases bcv_multiple_last w scanY with do'|⟨z,l,h,_,scanZ,hd,zl,cl,ly⟩
  · exact .inl (grp.single ((ag_rows w (first do' db) am_refl am_refl).mp ba) two)
  have hz := (count_read_counts w scanZ).1
  have zy := below zl ly
  have zx := bh_up w zy (bh_within yx)
  have zp := bh_up w zy (bh_within yp)
  have zt := (xs l z hz zp zl).mp cl
  refine .inr ⟨z,hz,zp,zt,ne zx,ne zy,?_⟩
  rcases bcv_multiple_last w scanZ with ho|⟨s,r,_,_,scanS,_,sr,cr,rz⟩
  · have bu := grp.single ((ag_rows w (first ho hd) am_refl am_refl).mp db) two
    exact grp.single ((ag_rows w bu am_refl am_refl).mp ba) three
  have hs := (count_read_counts w scanS).1
  have sz := below sr rz
  have sp := bh_up w sz (bh_within zp)
  have st := (xs r s hs sp sr).mp cr
  exact (ne sz (bcv_multiple_unique w hp hA hx hy hz hs xp yp zp sp xt yt zt st
    (ne yx) (ne zx) (ne zy) (ne (bh_up w sz (bh_within zx)))
      (ne (bh_up w sz (bh_within zy))))).elim

#print axioms bcv_multiple_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
