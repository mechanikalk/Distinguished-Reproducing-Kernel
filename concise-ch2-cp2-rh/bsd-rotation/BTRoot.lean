import BWReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p d c x y z : X}

/-- A square of a count has the same remainder as d. -/
def BTRoot (Q : X → X → Prop) (e o p d : X) : Prop :=
  ∃ r b, rc_count Q e o r ∧ am_mul Q e o r r b ∧ CongruentCount Q e o p b d

theorem bt_root_mul (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (left : BTRoot Q e o p x) (right : BTRoot Q e o p y)
    (xy : am_mul Q e o x y z) : BTRoot Q e o p z := by
  obtain ⟨r,_,hr,rr,ax⟩ := left
  obtain ⟨s,_,hs,ss,by'⟩ := right
  obtain ⟨t,ht,rs⟩ := cd_mul w hr hs
  obtain ⟨u,_,tt⟩ := cd_mul w ht ht
  exact ⟨t,u,ht,tt,residue_mul w hp.1 hp.2.1 ax by' (aq_quad w rs rs rr ss tt) xy⟩

/-- At the blank abscissa the ordinate squares to d³ modulo p.
    Multiplication by d or its inverse gives both directions. -/
theorem bt_root (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d) (cube : hs_cube Q e o d c) :
    (∃ y, rc_count Q e o y ∧ BQPoint Q e o p c o y) ↔ BTRoot Q e o p d := by
  obtain ⟨i,dd,di⟩ := cube
  have hi := count_mul w hd hd dd
  have hc := count_mul w hd hi di
  constructor
  · rintro ⟨y,hy,_,_,b,⟨_,_,oj⟩,ac,yy,ab⟩
    have ca := (rc_add_zero w ((am_zero w oj).mpr (.inl am_refl))).mp (an_swap w ac)
    have cb := residue_trans w hp.1 (residue_of_row w hp.1 hp.2.1 hc ca) ab
    have root : BTRoot Q e o p c := ⟨y,b,hy,yy,residue_symm cb⟩
    have cop : CountCoprime Q e o d p := by
      rintro a ha ad ⟨k,hk,ak⟩
      rcases hp.2.2.2 a k ha hk ak with ae|ke
      · exact ae
      have ap := am_congr w (am_one_right w (cd_axis w ha)) ak am_refl (am_rev ke)
      exact (pd (cd_move w ad ap am_refl)).elim
    obtain ⟨t,ht,v,dt,ve⟩ := count_inverse w hd hp.1 hp.2.1 cop
    obtain ⟨j,hj,tt⟩ := cd_mul w ht ht
    obtain ⟨u,hu,ij⟩ := cd_mul w hi hj
    obtain ⟨l,_,cj⟩ := cd_mul w hc hj
    have ue := residue_mul w hp.1 hp.2.1 ve ve (aq_quad w dd tt dt dt ij) am_one_left
    have ud := aq_comm w (bhc_assoc w di ij cj) (cd_axis w hu)
    have ld := residue_mul_right w hp.1 hp.2.1 ue hd ud am_one_left
    obtain ⟨r,a,hr,rr,al⟩ := bt_root_mul w hp root
      ⟨t,j,ht,tt,residue_refl w hj hp.1 hp.2.1⟩ cj
    exact ⟨r,a,hr,rr,residue_trans w hp.1 al ld⟩
  intro root
  obtain ⟨y,b,hy,yy,bc⟩ := bt_root_mul w hp root
    ⟨d,i,hd,dd,residue_refl w hi hp.1 hp.2.1⟩ di
  exact ⟨y,hy,o,c,b,⟨o,am_zero_left,am_zero_left⟩,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).1,yy,residue_symm bc⟩

#print axioms BTRoot
#print axioms bt_root_mul
#print axioms bt_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
