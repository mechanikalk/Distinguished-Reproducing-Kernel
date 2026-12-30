import BQCell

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


/-- One extra unit for the unique point at infinity of the cubic. -/
def BQCount (Q : X → X → Prop) (e o p c n : X) : Prop :=
  ∃ m a s, am_mul Q e o p p m ∧ CountRead Q e o (BQHit Q e o p c) m a s ∧
    IntrinsicSum Q a e n

theorem bq_reduce (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (xx : hs_cube Q e o x a) (ac : IntrinsicSum Q a c b) (yy : am_mul Q e o y y d)
    (left : CountDivision Q e o p b i u) (right : CountDivision Q e o p d j v) :
    BQPoint Q e o p c x y ↔ SameRow Q u v := by
  refine ⟨?_,fun uv => ⟨a,b,d,xx,ac,yy,i,j,v,residue_move w left uv,right⟩⟩
  rintro ⟨A,B,D',⟨r,sq,cube⟩,add,mul,k,l,t,⟨hk,ht,tp,z,pk,zt⟩,hl,ht',tp',s,pl,st⟩
  obtain ⟨q,qq,xq⟩ := xx
  have eq := am_congr w cube xq am_refl (am_congr w sq qq am_refl am_refl)
  have Bb := (an_group w).single ((ag_rows w eq am_refl am_refl).mp add) ac
  have Dd := am_congr w mul yy am_refl am_refl
  have first : CountDivision Q e o p b k t := ⟨hk,ht,tp,z,pk,(ag_rows w am_refl am_refl Bb).mp zt⟩
  have last : CountDivision Q e o p d l t := ⟨hl,ht',tp',s,pl,(ag_rows w am_refl am_refl Dd).mp st⟩
  exact am_trans (residue_unique w hp left first).2 (residue_unique w hp last right).2

theorem bq_decide (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (np : ¬ SameRow Q p o) (hc : rc_count Q e o c) (ht : rc_count Q e o t) :
    BQHit Q e o p c t ∨ ¬ BQHit Q e o p c t := by
  rcases rc_cases ht with to'|⟨l,hl,le⟩
  · refine .inr ?_
    rintro ⟨_,_,⟨_,ae,div⟩,_⟩
    exact roc_live w (residue_count w hp div) ae to'
  obtain ⟨y,x,div⟩ := residue_exists w hl hp np
  have cell : BQCell Q e o p t x y := ⟨l,le,div⟩
  have hx := div.2.1
  obtain ⟨r,hr,sq⟩ := cd_mul w hx hx
  obtain ⟨a,ha,cube⟩ := cd_mul w hx hr
  obtain ⟨b,ac⟩ := (an_group w).reversible.toProbeSum.total a c
  obtain ⟨d,hd,yy⟩ := cd_mul w div.1 div.1
  obtain ⟨i,u,left⟩ := residue_exists w (count_add w ha hc ac) hp np
  obtain ⟨j,v,right⟩ := residue_exists w hd hp np
  have eq := (bq_hit (c:=c) w hp cell).trans (bq_reduce w hp ⟨r,sq,cube⟩ ac yy left right)
  rcases hs_row_cases w u v with yes|no
  · exact .inl (eq.mpr yes)
  exact .inr (fun h => no (eq.mp h))

theorem bq_count (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (np : ¬ SameRow Q p o) (hc : rc_count Q e o c) :
    ∃ n, BQCount Q e o p c n ∧ rc_count Q e o n ∧ ¬ SameRow Q n o ∧
      ∀ r, BQCount Q e o p c r → SameRow Q n r := by
  obtain ⟨m,hm,pp⟩ := cd_mul w hp hp
  obtain ⟨a,s,read⟩ := count_read_exists w (T:=BQHit Q e o p c)
    (fun _ ht => bq_decide w hp np hc ht) hm
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have ha := (count_read_counts w read).2.1
  refine ⟨n,⟨m,a,s,pp,read,ae⟩,rc_succ ha ae,roc_live w ha ae,?_⟩
  rintro r ⟨b,d,t,sq,other,de⟩
  have ad := (count_read_unique w (T:=BQHit Q e o p c) (U:=BQHit Q e o p c)
    (fun _ _ _ _ xy => ⟨fun h => bq_hit_move w h xy,fun h => bq_hit_move w h (am_rev xy)⟩)
    read other (am_congr w pp sq am_refl am_refl)).1
  exact (an_group w).single ((ag_rows w ad am_refl am_refl).mp ae) de

#print axioms BQCount
#print axioms bq_reduce
#print axioms bq_decide
#print axioms bq_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
