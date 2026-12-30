import BPVisit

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


variable {g h A B G H R S T U V W : X}

/-- Descend on the proposed clearing count. The induction statement
    admits a running denominator b, so removing a factor of two never
    requires a lowest-terms representative. -/
theorem bp_scale (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (prime : CountPrime Q e o n) (nn : am_mul Q e o n n j) (cube : hs_cube Q e o n c)
    (ept : FibrePoint Q e o c e q) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    BPOutside Q e o K L i p n q c d := by
  have one := zr_whole w (.inl (count_one w))
  have hc := bp_whole_cube w (.inl prime.1) cube
  let Test := fun d => ¬ SameRow Q d o →
    ∀ x y b a H, BPVisit Q e o n q c x y → ZRational Q e o x → ZRational Q e o y →
      FibrePoint Q e o c x y → am_mul Q e o b x a → Whole Q e o a → Whole Q e o b →
      ¬ BPEven Q e o n a → ¬ SameRow Q b o → am_mul Q e o d b H →
      BPOutside Q e o K L i p n q c H
  have step : ∀ d, rc_count Q e o d → (∀ r, rc_count Q e o r → Smaller Q e o r d → Test r) →
      Test d := by
    intro D hD ih nD x y b a H visit rx ry pt bx ha hb oa nb db
    obtain ⟨z,v,g,B,A,visitZ,rz,rv,onZ,from',eg,bg,hB,nB,Bz,hA,oA⟩ :=
      bp_extend w kc lc hi hp pn two en curve prime nn hc visit rx ry pt bx ha hb oa
    rcases cd_decide w prime.1 hD with yes|no
    · obtain ⟨r,s,t,hr,nr,drop,hs,rt,Hs⟩ := bp_drop w prime bg eg nD db yes
      exact bp_smaller_scale w hs Hs (ih r hr drop nr z v B A t visitZ rz rv onZ Bz hA hB oA nB rt)
    exact ⟨z,v,visitZ,rz,rv,onZ,from',
      bp_both w kc lc hi hp pn prime en rz nb hb bg eg hB Bz hA oA hD db no⟩
  exact row_count_descent w Test step hd nd e q e e d (fun _ start _ => start)
    one (zr_add w one (zr_whole w (.inl prime.1)) en) ept am_one_left
    (.inl (count_one w)) (.inl (count_one w)) (bp_odd_one w prime) (am_one_live w)
    (am_one_right w (cd_axis w hd))

#print axioms bp_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
