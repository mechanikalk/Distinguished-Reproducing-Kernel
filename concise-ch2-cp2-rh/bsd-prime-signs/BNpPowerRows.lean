import BGdReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f d n p q k : X}

/-- Exactly the positive powers of single prime rows. -/
def BNpPower (Q : X → X → Prop) (e o d : X) : Prop :=
  ∃ p k, CountPrime Q e o p ∧ rpow_at Q e o p k d ∧ ¬ SameRow Q k o

/-- Keep the input reading at those powers, with zero elsewhere. -/
def BNpOnly (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (d x : X) : Prop :=
  (BNpPower Q e o d ∧ F d x) ∨ (¬ BNpPower Q e o d ∧ SameRow Q x o)

theorem bnp_power_move (w : rw_marked Q e o f M D P)
    (dn : SameRow Q d n) (power : BNpPower Q e o d) : BNpPower Q e o n := by
  obtain ⟨p,k,hp,pow,nk⟩ := power
  exact ⟨p,k,hp,rpow_move w pow am_refl am_refl dn,nk⟩

theorem bnp_power_prime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k d) (hq : CountPrime Q e o q)
    (qd : CountDvd Q e o q d) : SameRow Q p q :=
  (hs_row_cases w p q).resolve_right (fun ne =>
    (multiplicity_support w hq ((multiplicity_power w hp pow q).2 ne)).mp qd am_refl)

/-- Strip one full prime block. A nonunit remainder supplies a second
    prime divisor, which a single prime power cannot have. -/
theorem bnp_power_cases (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BNpPower Q e o n ∨ ¬ BNpPower Q e o n := by
  rcases hs_row_cases w n e with ne|ne
  · refine .inr ?_
    rintro ⟨p,k,hp,pow,nk⟩
    exact nk (tally_unit w ((multiplicity_power w hp pow p).1 am_refl) ne)
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  obtain ⟨k,d,m,block⟩ := bx_block_exists w hn nn hp pn
  have hd := (bx_block_info w block).1
  obtain ⟨_,nk,pow,hm,pm,dm⟩ := block
  rcases hs_row_cases w m e with me|me
  · have nd := am_congr w dm (am_one_right w (cd_axis w hd)) am_refl me
    exact .inl (bnp_power_move w (am_rev nd) ⟨p,k,hp,pow,nk⟩)
  obtain ⟨q,hq,qm⟩ := count_prime_factor w hm (fun mo => pm (cd_zero w hp.1 mo)) me
  have qn := cd_trans w qm ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
  refine .inr ?_
  rintro ⟨r,j,hr,rj,_⟩
  have rp := bnp_power_prime w hr rj hp pn
  have rq := bnp_power_prime w hr rj hq qn
  exact pm (cd_move w qm (am_trans (am_rev rq) rp) am_refl)

theorem bnp_only (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    BOData Q e o (BNpOnly Q e o F) := by
  refine ⟨?_,?_,?_⟩
  · intro d hd nd
    rcases bnp_power_cases w hd nd with yes|no
    · obtain ⟨x,dx⟩ := data.1 d hd nd
      exact ⟨x,.inl ⟨yes,dx⟩⟩
    exact ⟨o,.inr ⟨no,am_refl⟩⟩
  · rintro d x hd nd (⟨_,dx⟩|⟨_,xo⟩)
    · exact data.2.1 d x hd nd dx
    exact .inl (rc_null xo)
  rintro d n x y hd nd dn (⟨yes,dx⟩|⟨no,xo⟩) (⟨hit,ny⟩|⟨miss,yo⟩)
  · exact data.2.2 d n x y hd nd dn dx ny
  · exact (miss (bnp_power_move w dn yes)).elim
  · exact (no (bnp_power_move w (am_rev dn) hit)).elim
  exact am_trans xo (am_rev yo)

#print axioms BNpPower
#print axioms BNpOnly
#print axioms bnp_power_move
#print axioms bnp_power_prime
#print axioms bnp_power_cases
#print axioms bnp_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
