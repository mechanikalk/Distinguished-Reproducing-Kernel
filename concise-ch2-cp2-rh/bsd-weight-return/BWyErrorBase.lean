import BPyColumn
import BNpPowerRows
import BSpRoughAvoid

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The omitted column one exponent beyond the retained power. Only
    surviving positive prime powers whose next power divides the
    common clearing contribute. -/
def BWyError (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r t l d u : X) : Prop :=
  ((¬ BNpPower Q e o d ∨ ¬ BSpAvoid Q e o t d) ∧ SameRow Q u o) ∨
    (BSpAvoid Q e o t d ∧ ∃ p k j m b x, CountPrime Q e o p ∧
      rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ IntrinsicSum Q k e j ∧
      am_mul Q e o p d m ∧ rpow_at Q e o r j b ∧ G b x ∧
      ((¬ CountDvd Q e o m l ∧ SameRow Q u o) ∨
        (CountDvd Q e o m l ∧ ∃ z, am_mul Q e o l x z ∧ am_mul Q e o m u z)))

/-- The input fixes the prime and the exponent by its multiplicity.
    Hence the two successor powers and the charged row are forced. -/
theorem bwy_error_same (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : CountPrime Q e o r) (nd : ¬ SameRow Q d o) (dn : SameRow Q d n)
    (left : BWyError Q e o G r t l d u) (right : BWyError Q e o G r t l n v) :
    SameRow Q u v := by
  rcases left with ⟨no,uo⟩|⟨keep,p,k,j,m,b,x,hp,pd,nk,kj,dm,rb,bx,pay⟩
  · rcases right with ⟨_,vo⟩|⟨ok,q,a,_,_,_,_,hq,qn,na,_⟩
    · exact am_trans uo (am_rev vo)
    rcases no with miss|miss
    · exact (miss (bnp_power_move w (am_rev dn) ⟨q,a,hq,qn,na⟩)).elim
    exact (miss ((bsp_avoid_move w dn).mpr ok)).elim
  rcases right with ⟨no,_⟩|⟨_,q,a,c,s,g,y,hq,qn,na,ac,ns,rg,gy,paid⟩
  · rcases no with miss|miss
    · exact (miss (bnp_power_move w dn ⟨p,k,hp,pd,nk⟩)).elim
    exact (miss ((bsp_avoid_move w dn).mp keep)).elim
  have qd := rpow_move w qn am_refl am_refl (am_rev dn)
  have qa := (multiplicity_power w hq qd q).1 am_refl
  have pq := bnp_power_prime w hp pd hq ((multiplicity_support w hq qa).mpr na)
  have ms := am_congr w dm ns pq dn
  rcases pay with ⟨no,uo⟩|⟨yes,z,lx,mu⟩ <;> rcases paid with ⟨miss,vo⟩|⟨hit,i,ly,sv⟩
  · exact am_trans uo (am_rev vo)
  · exact (no (cd_move w hit (am_rev ms) am_refl)).elim
  · exact (miss (cd_move w yes ms am_refl)).elim
  have ka := tally_unique w (hit_weight w q) ((multiplicity_power w hp pd q).1 pq) qa
  have jc := (an_group w).single ((ag_rows w ka am_refl am_refl).mp kj) ac
  have bg := rpow_congr w rb rg am_refl jc
  have xy := data.2.2 b g x y (bmo_count w hr.1 rb) (bmo_live w hr.2.1 rb) bg bx gy
  exact (am_cancel w (aq_live w dm hp.2.1 nd) mu
    (am_move w sv (am_rev ms) am_refl am_refl)).mpr (am_congr w lx ly am_refl xy)

#print axioms BWyError
#print axioms bwy_error_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
