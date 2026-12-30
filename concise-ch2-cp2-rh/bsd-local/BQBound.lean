import BQFibre
import BQPack
import BQHits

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


/-- A single hit excludes a blank count, even with repeated row names. -/
theorem bq_live (w : rw_marked Q e o f M D P)
    (read : CountRead Q e o (BQHit Q e o p c) m a s)
    (seen : BQSeen Q e o (BQHit Q e o p c) m t) : ¬ SameRow Q a o := by
  refine (read (fun m a _ => rc_count Q e o a ∧
    ∀ t, BQSeen Q e o (BQHit Q e o p c) m t → ¬ SameRow Q a o) ?_ ?_).2 t seen
  · intro u v _ uo vo _
    refine ⟨rc_null vo,?_⟩
    rintro i ⟨hi,ni,⟨_,hd,id'⟩,_⟩ _
    exact ni (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl uo).mp id')).1
  rintro u v i _ j _ _ ⟨hi,old⟩ uv (⟨_,ij,_⟩|⟨miss,ij,_⟩)
  · exact ⟨rc_succ hi ij,fun _ _ => roc_live w hi ij⟩
  refine ⟨count_move w hi ij,?_⟩
  rintro l ⟨hl,nl,lv,hit⟩ jo
  have lu := bqh_back w uv lv (fun eq => miss (bq_hit_move w hit eq))
  exact old l ⟨hl,nl,lu,hit⟩ (am_trans ij jo)

/-- The original chord has a point at the unit abscissa. Its
    reduced ordinate supplies an actual hit at every prime. -/
theorem bq_first (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (grid : BQGrid Q e o p m)
    (hq : rc_count Q e o q) (first : FibrePoint Q e o c e q)
    (read : CountRead Q e o (BQHit Q e o p c) m a s) : ¬ SameRow Q a o := by
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i o := fun io =>
    hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  obtain ⟨k,y,hk,hy,yp,_,pk,ky⟩ := residue_exists w hq hp.1 hp.2.1
  have qy := residue_symm (residue_add_multiple w hy hp.1 hp.2.1 hk pk (an_swap w ky))
  obtain ⟨l,r,el,qq,lc⟩ := first
  obtain ⟨d,_,yy⟩ := cd_mul w hy hy
  obtain ⟨t,ht,nt,tm,cell,_⟩ := grid.2 e y (count_one w) hy ⟨i,hi,ni,an_swap w ie⟩ yp
  exact bq_live (t:=t) w read ⟨ht,nt,tm,e,y,cell,l,r,d,el,lc,yy,
    residue_mul w hp.1 hp.2.1 qy qy qq yy⟩

/-- Strict on each side. The two witnesses are the original unit
    abscissa for positivity and the blank ordinate for the upper bound. -/
theorem bq_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (cube : hs_cube Q e o n c) (first : FibrePoint Q e o c e q)
    (hp : CountPrime Q e o p) (grid : BQGrid Q e o p m)
    (read : CountRead Q e o (BQHit Q e o p c) m a s)
    (pp : IntrinsicSum Q p p d) :
    ¬ SameRow Q a o ∧ Smaller Q e o a d := by
  have hn := rc_succ (count_one w) two
  refine ⟨bq_first w hp grid (count_add w (count_one w) hn en) first read,?_⟩
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i o := fun io =>
    hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  obtain ⟨k,hk,ke⟩ := (rc_cases hi).resolve_left ni
  have kn := az_rotate w ke two ie
  have kp : Smaller Q e o k p := ⟨n,hn,roc_live w (count_one w) two,kn⟩
  refine (bq_pack (V:=fun t x => ∃ y, BQCell Q e o p t x y)
    w two hp.1 hk pp read ?_ ?_ ?_ ?_).2 kp
  · rintro t x y _ ⟨u,cu⟩ ⟨v,cv⟩
    exact (bq_cell_unique w hp.1 cu cv am_refl).1
  · rintro t x y ⟨u,l,le,div⟩ xy
    exact ⟨u,l,le,residue_move w div xy⟩
  · rintro t ⟨ht,nt,tm,_⟩
    obtain ⟨x,y,hx,_,xp,_,cell,_⟩ := grid.1 t ht nt tm
    exact ⟨x,hx,xp,y,cell⟩
  exact fun x hx xp _ sub _ _ => bq_fibre w two cube hp grid kn hx xp sub

#print axioms bq_live
#print axioms bq_first
#print axioms bq_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
