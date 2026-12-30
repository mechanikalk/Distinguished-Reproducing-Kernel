import BMdReturn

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

/-- A negative reading in the column of p within this prefix.
    The exponent need not be the same for different columns. -/
def BWsSeen (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (n p : X) : Prop :=
  ∃ i d y, rpow_at Q e o p i d ∧ ¬ SameRow Q i o ∧ Within Q e o d n ∧
    G d y ∧ Smaller Q e o y o

theorem bws_seen_move (w : rw_marked Q e o f M D P)
    (pq : SameRow Q p q) (hit : BWsSeen Q e o G n p) : BWsSeen Q e o G n q := by
  obtain ⟨i,d,y,pow,ni,dn,dy,neg⟩ := hit
  exact ⟨i,d,y,rpow_move w pow pq am_refl am_refl,ni,dn,dy,neg⟩

/-- Scan the original prefix once for a fixed prime. At the last
    index a negative prime-power entry belongs to this column exactly
    when the prime divides that index. -/
theorem bws_seen_cases (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p) (hn : rc_count Q e o n) :
    BWsSeen Q e o G n p ∨ ¬ BWsSeen Q e o G n p := by
  have src := bnp_only w data
  refine rc_induct hn (fun j => BWsSeen Q e o G j p ∨ ¬ BWsSeen Q e o G j p) ?_ ?_
  · intro j jo
    refine .inr ?_
    rintro ⟨_,d,_,pow,_,⟨_,ha,da⟩,_⟩
    obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
    exact nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl jo).mp da)).1
  intro k j hk ih kj
  rcases ih with ⟨i,d,y,pow,ni,dk,dy,neg⟩|old
  · exact .inl ⟨i,d,y,pow,ni,within_trans w dk ⟨e,count_one w,kj⟩,dy,neg⟩
  have hj := rc_succ hk kj
  have nj := roc_live w hk kj
  obtain ⟨v,jv⟩ := src.1 j hj nj
  have skip : (CountDvd Q e o p j → Smaller Q e o v o → False) →
      ¬ BWsSeen Q e o G j p := by
    rintro bad ⟨i,d,y,pow,ni,dj,dy,⟨a,ha,na,ya⟩⟩
    rcases hs_row_cases w d j with eq|ne
    · have tally := (multiplicity_power w hp pow p).1 am_refl
      obtain ⟨hd,nd⟩ := tally_input w tally
      have yv := src.2.2 d j y v hd nd eq (.inl ⟨⟨p,i,hp,pow,ni⟩,dy⟩) jv
      exact bad (cd_move w ((multiplicity_support w hp tally).mpr ni) am_refl eq)
        ⟨a,ha,na,(ag_rows w yv am_refl am_refl).mp ya⟩
    exact old ⟨i,d,y,pow,ni,bqh_back w kj dj ne,dy,a,ha,na,ya⟩
  rcases cd_decide w hp.1 hj with pj|miss
  · rcases bsp_compare w (rc_null (show SameRow Q o o from am_refl))
        (src.2.1 j v hj nj jv) with pos|neg
    · exact .inr (skip (fun _ bad => read_no_back w bad pos))
    have nv : ¬ SameRow Q v o := fun vo => read_no_back w neg
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev vo)⟩
    obtain ⟨⟨q,i,hq,pow,ni⟩,read⟩ := jv.resolve_right (fun bad => nv bad.2)
    have qp := bnp_power_prime w hq pow hp pj
    exact .inl ⟨i,j,v,rpow_move w pow qp am_refl am_refl,ni,bo_inside w,read,neg⟩
  exact .inr (skip (fun hit _ => miss hit))

#print axioms BWsSeen
#print axioms bws_seen_move
#print axioms bws_seen_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
