import BKrBase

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

theorem bkr_grid (w : rw_marked Q e o f M D P) (grid : BUCount Q e o A B p N) :
    rc_count Q e o N ∧ ¬ SameRow Q N o := by
  obtain ⟨_,_,_,_,scan,ae⟩ := bv_first grid
  have ha := (count_read_counts w scan).2.1
  exact ⟨rc_succ ha ae,roc_live w ha ae⟩

/-- An input determines the prime, its multiplicity, both column
    entries and the common grid count. -/
theorem bkr_same (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (hr : CountPrime Q e o r)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : SameRow Q d n)
    (left : BKrCredit Q e o A B G r t l d u) (right : BKrCredit Q e o A B G r t l n v) :
    SameRow Q u v := by
  rcases left with ⟨no,uo⟩|⟨keep,p,k,y,b,x,N,hp,pd,nk,dy,rb,bx,Np,pay⟩
  · rcases right with ⟨_,vo⟩|⟨ok,q,a,_,_,_,_,hq,qn,na,_⟩
    · exact am_trans uo (am_rev vo)
    rcases no with miss|miss
    · exact (miss (bnp_power_move w (am_rev dn) ⟨q,a,hq,qn,na⟩)).elim
    exact (miss ((bsp_avoid_move w dn).mpr ok)).elim
  rcases right with ⟨no,_⟩|⟨_,q,a,z,c,i,E,hq,qn,na,nz,rc,ci,Eq,paid⟩
  · rcases no with miss|miss
    · exact (miss (bnp_power_move w dn ⟨p,k,hp,pd,nk⟩)).elim
    exact (miss ((bsp_avoid_move w dn).mp keep)).elim
  have qd := rpow_move w qn am_refl am_refl (am_rev dn)
  have qa := (multiplicity_power w hq qd q).1 am_refl
  have pq := bnp_power_prime w hp pd hq ((multiplicity_support w hq qa).mpr na)
  obtain ⟨R,_,_,one⟩ := bu_count w hA hB hp
  have NE := am_trans (am_rev (one p N am_refl Np)) (one q E pq Eq)
  rcases pay with ⟨no,uo⟩|⟨yes,s,α,γ,dy',sx,lt,Nu⟩ <;>
    rcases paid with ⟨miss,vo⟩|⟨hit,t,β,δ,nz',ti,lb,Ev⟩
  · exact am_trans uo (am_rev vo)
  · exact (no (cd_move w hit (am_rev NE) am_refl)).elim
  · exact (miss (cd_move w yes NE am_refl)).elim
  have ka := tally_unique w (hit_weight w q) ((multiplicity_power w hp pd q).1 pq) qa
  have bc := rpow_congr w rb rc am_refl ka
  have xi := (bo_repeat_data w data).2.2 b c x i (bmo_count w hr.1 rb)
    (bmo_live w hr.2.1 rb) bc bx ci
  have yz := data.2.2 d n y z hd nd dn dy nz
  have st := (an_group w).single ((ag_rows w dn yz am_refl).mp dy') nz'
  have ab := (an_group w).single ((ag_rows w st xi am_refl).mp sx) ti
  exact (am_cancel w (bkr_grid w Np).2 Nu (am_move w Ev (am_rev NE) am_refl am_refl)).mpr
    (am_congr w lt lb am_refl ab)

#print axioms bkr_grid
#print axioms bkr_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
