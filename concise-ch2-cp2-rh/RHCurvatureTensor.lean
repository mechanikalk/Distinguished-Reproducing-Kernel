import RHCurvatureOperator
import RHScalarTrace
import RHSectionals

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- Lower the last index of the mixed coefficient of the connection. -/
def CurvatureTensor (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u j v l s : X) :=
  ∃ r, CurvatureStep Q e o sign x y u j v r ∧ TangentPair Q e o sign x y r l s

theorem tensor_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e y d) (nd : ¬ SameRow Q d o) (u j v l : X) :
    ∃ s, CurvatureTensor Q e o sign x y u j v l s := by
  obtain ⟨r,h⟩ := curvature_total w base nd u j v
  obtain ⟨_,g⟩ := tangent_total w base nd r l
  exact ⟨_,r,h,g⟩

theorem tangent_read (w : rw_marked Q e o f M D P)
    (h : TangentPair Q e o sign x y u j a) (gu : FirstResponse Q e o sign x y u p) :
    ap_value Q e o p j a := by
  obtain ⟨_,g,r⟩ := h
  exact ap_compat w r (metric_unique w ((response_iff w).mp g) ((response_iff w).mp gu))
    am_refl am_refl

theorem signed_term (w : rw_marked Q e o f M D P) (h : hs_sign Q o sign a c)
    (ab : am_mul Q e o a b i) (cb : am_mul Q e o c b k) (rb : Aligned Q e b) :
    hs_sign Q o sign i k := hs_sign_scale w h (aq_comm w ab rb) (aq_comm w cb rb)

/-- Evaluate a given change against l, without choosing a preferred
    representative for any of the four metric readings. -/
theorem curvature_evaluate (w : rw_marked Q e o f M D P)
    (h : CurvatureStep Q e o sign x y u j v r)
    (uj : TangentPair Q e o sign x y u j a) (vl : TangentPair Q e o sign x y v l b)
    (vj : TangentPair Q e o sign x y v j c) (ul : TangentPair Q e o sign x y u l d)
    (ab : am_mul Q e o a b i) (cd : am_mul Q e o c d k) (ik : IntrinsicSum Q i k t) :
    TangentPair Q e o sign x y r l s ↔ hs_sign Q o sign t s := by
  obtain ⟨p,gu,pj⟩ := uj
  obtain ⟨q,gv,qj⟩ := vj
  obtain ⟨A,sa⟩ := hs_sign_total w sign a
  obtain ⟨C,sc⟩ := hs_sign_total w sign c
  have jp : SignedProbe Q e o sign j p A := ⟨a,pj,sa⟩
  have jq : SignedProbe Q e o sign j q C := ⟨c,qj,sc⟩
  have ra := signed_axis w jp
  have rc := signed_axis w jq
  obtain ⟨z,sum⟩ := frame_sum_total w ra rc q p
  have gz := response_linear w gv gu ((curvature_operator w gu gv jp jq).mp h) sum
  obtain ⟨_,_,aq,cp,zsum⟩ := sum
  obtain ⟨B,Ab,_⟩ := am_total w ra b
  obtain ⟨E,Cd,_⟩ := am_total w rc d
  have iff' := trace_sign_sum (s:=s) w (signed_term w sa ab Ab (tangent_axis w vl))
    (signed_term w sc cd Cd (tangent_axis w ul)) ik
  have pair {m : X} (add : IntrinsicSum Q B E m) : ap_value Q e o z l m :=
    ap_add w (ap_linear w (tangent_read w vl gv) aq Ab)
      (ap_linear w (tangent_read w ul gu) cp Cd) zsum add
  constructor
  · intro sl
    obtain ⟨_,add⟩ := (an_group w).reversible.toProbeSum.total B E
    exact iff'.mp ((ag_rows w am_refl am_refl
      (ap_unique w (pair add) (tangent_read w sl gz))).mp add)
  exact fun ts => ⟨z,gz,pair (iff'.mpr ts)⟩

/-- The full four-direction formula. Regularity is recovered from
    either side of the equivalence. -/
theorem curvature_tensor (w : rw_marked Q e o f M D P) :
    CurvatureTensor Q e o sign x y u j v l s ↔ SpaceValue Q e o sign x y u j v l s := by
  constructor
  · rintro ⟨r,h,sl⟩
    have regular := sl
    obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
    obtain ⟨a,uj⟩ := tangent_total w base nd u j
    obtain ⟨b,vl⟩ := tangent_total w base nd v l
    obtain ⟨c,vj⟩ := tangent_total w base nd v j
    obtain ⟨d,ul⟩ := tangent_total w base nd u l
    obtain ⟨i,ab,_⟩ := am_total w (tangent_axis w uj) b
    obtain ⟨k,cd,_⟩ := am_total w (tangent_axis w vj) d
    obtain ⟨t,ik⟩ := (an_group w).reversible.toProbeSum.total i k
    exact ⟨a,b,c,d,i,k,t,uj,vl,vj,ul,ab,cd,ik,(curvature_evaluate w h uj vl vj ul ab cd ik).mp sl⟩
  rintro ⟨_,_,_,_,_,_,_,uj,vl,vj,ul,ab,cd,ik,ts⟩
  have regular := uj
  obtain ⟨_,⟨_,_,_,_,_,base,nd,_⟩,_⟩ := regular
  obtain ⟨r,h⟩ := curvature_total w base nd u j v
  exact ⟨r,h,(curvature_evaluate w h uj vl vj ul ab cd ik).mpr ts⟩

theorem tensor_bisection (w : rw_marked Q e o f M D P)
    (hu : TangentPair Q e o sign x x u u a) (hv : TangentPair Q e o sign x x v v b)
    (vu : TangentPair Q e o sign x x v u c) :
    CurvatureTensor Q e o sign x x u u v v s ↔ ∃ i k t, am_mul Q e o a b i ∧
      NormAt Q e o c k ∧ IntrinsicSum Q i k t ∧ hs_sign Q o sign t s :=
  (curvature_tensor w).trans (space_bisection w hu hv vu)

theorem tensor_section (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (nu : ¬ SameRow Q u o) (hu : TangentPair Q e o sign x x u u a)
    (sq : am_mul Q e o a a b) (two : IntrinsicSum Q e e c) :
    ¬ SameRow Q b o ∧ (CurvatureTensor Q e o sign x x u u u u s ↔
      ∃ t, hs_sign Q o sign c t ∧ am_mul Q e o t b s) := by
  obtain ⟨nz,h⟩ := space_section (s:=s) w base pd nu hu sq two
  exact ⟨nz,(curvature_tensor w).trans h⟩

#print axioms CurvatureTensor
#print axioms tensor_total
#print axioms tangent_read
#print axioms signed_term
#print axioms curvature_evaluate
#print axioms curvature_tensor
#print axioms tensor_bisection
#print axioms tensor_section
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
