import OPOrbitLabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Small primes use their own rows. Above the cutoff J the two
    exponents give the row J+jW+x. -/
def OPOrbitTag (Q : X → X → Prop) (e o r J W q L : X) : Prop :=
  (Smaller Q e o q J ∧ SameRow Q q L) ∨
  (Within Q e o J L ∧ ∃ j a i b x v y,
    rpow_at Q e o q j a ∧ (¬ SameRow Q j o) ∧ DivisorRead Q e o a i b ∧
    rpow_at Q e o r x b ∧ Smaller Q e o x W ∧ am_mul Q e o j W v ∧
    IntrinsicSum Q v x y ∧ IntrinsicSum Q J y L)

/-- Equal labels force equality of both exponents, hence equality
    of the prime bases by the strict divisor reading at fixed length. -/
theorem op_orbit_tag {J W : X} (w : rw_marked Q e o f M D P)
    (hw : rc_count Q e o W) (hq : CountPrime Q e o q) (hp : CountPrime Q e o p)
    (left : OPOrbitTag Q e o r J W q l) (right : OPOrbitTag Q e o r J W p t)
    (lt : SameRow Q l t) : SameRow Q q p := by
  rcases left with ⟨qj,ql⟩|⟨jl,j,a,i,b,x,v,y,qj,nj,first,rx,xw,jw,vx,jy⟩
  · rcases right with ⟨_,pt⟩|⟨jt,_⟩
    · exact am_trans ql (am_trans lt (am_rev pt))
    exact (read_no_back w qj (within_trans w jt ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_rev (am_trans ql lt))⟩)).elim
  rcases right with ⟨pj,pt⟩|⟨_,k,c,d,g,u,f',z,pk,_,second,ru,uw,kw,pu,jz⟩
  · exact (read_no_back w pj (within_trans w jl ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_trans lt (am_rev pt))⟩)).elim
  obtain ⟨jk,xu⟩ := op_orbit_unlabel w hw (rpow_count qj) (rpow_count rx) xw jw vx jy
    (rpow_count pk) (rpow_count ru) uw kw pu jz lt
  exact op_exact_base w hq hp nj qj pk first second jk (rpow_congr w rx ru am_refl xu)

#print axioms OPOrbitTag
#print axioms op_orbit_tag
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
