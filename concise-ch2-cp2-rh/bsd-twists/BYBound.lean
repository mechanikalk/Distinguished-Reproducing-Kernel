import BYAnchor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d k m n p s x : X}
variable {H : X → Prop}

/-- A third hit repeats a row. At any abscissa supporting the
    blank ordinate, even a second hit must repeat a row. -/
theorem by_fibre (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hp : CountPrime Q e o p) (grid : BQGrid Q e o p m)
    (anchor : BQPoint Q e o p c k o) (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
    (sub : ∀ t, BQSeen Q e o H m t →
      BQSeen Q e o (BQHit Q e o p c) m t ∧ ∃ y, BQCell Q e o p t x y)
    (read : CountRead Q e o H m a s) :
    Within Q e o a n ∧ (SameRow Q x k → Smaller Q e o a n) := by
  have row := fun t (ht : BQSeen Q e o H m t) => bq_observe w hp grid hx xp (sub t ht)
  have atMost : ∀ i j l, BQSeen Q e o H m i → BQSeen Q e o H m j → BQSeen Q e o H m l →
      ¬ SameRow Q i j → ¬ SameRow Q i l → ¬ SameRow Q j l → False := by
    intro i j l hi hj hl ij il jl
    obtain ⟨u,hu,up,one,_,fromU⟩ := row i hi
    obtain ⟨v,hv,vp,other,cv,fromV⟩ := row j hj
    obtain ⟨r,hr,rp,last,cr,_⟩ := row l hl
    have uv := (bq_roots w hp hx hu hv up vp one other).resolve_left
      (fun eq => ij (fromU j v eq cv))
    have ur := (bq_roots w hp hx hu hr up rp one last).resolve_left
      (fun eq => il (fromU l r eq cr))
    exact jl (fromV l r ((an_group w).cancel uv ur am_refl) cr)
  have result := bq_few w two read atMost
  refine ⟨result.1,?_⟩
  intro xk
  have blank := bq_point_move w anchor (am_rev xk) am_refl
  apply result.2
  intro i j hi hj
  obtain ⟨u,hu,up,one,_,fromU⟩ := row i hi
  obtain ⟨v,hv,vp,other,cv,_⟩ := row j hj
  have uo := by_blank w hp hx hu up one blank
  have vo := by_blank w hp hx hv vp other blank
  exact fromU j v (am_trans uo (am_rev vo)) cv

/-- The same point with blank ordinate supplies a hit and makes the
    packing bound strict, even when the prime divides the cube. -/
theorem by_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (hp : CountPrime Q e o p) (grid : BQGrid Q e o p m)
    (read : CountRead Q e o (BQHit Q e o p c) m a s)
    (pp : IntrinsicSum Q p p b) : ¬ SameRow Q a o ∧ Smaller Q e o a b := by
  obtain ⟨k,hk,kp,_,anchor⟩ := by_anchor w hd cube hp
  have op : Smaller Q e o o p :=
    ⟨p,hp.1,hp.2.1,((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1⟩
  obtain ⟨t,ht,nt,tm,cell,_⟩ := grid.2 k o hk (rc_null am_refl) kp op
  refine ⟨bq_live (t:=t) w read ⟨ht,nt,tm,k,o,cell,anchor⟩,?_⟩
  refine (bq_pack (V:=fun t x => ∃ y, BQCell Q e o p t x y)
    w two hp.1 hk pp read ?_ ?_ ?_ ?_).2 kp
  · rintro t x y _ ⟨u,cu⟩ ⟨v,cv⟩
    exact (bq_cell_unique w hp.1 cu cv am_refl).1
  · rintro t x y ⟨u,l,le,div⟩ xy
    exact ⟨u,l,le,residue_move w div xy⟩
  · rintro t ⟨ht,nt,tm,_⟩
    obtain ⟨x,y,hx,_,xp,_,cell,_⟩ := grid.1 t ht nt tm
    exact ⟨x,hx,xp,y,cell⟩
  exact fun x hx xp _ sub _ _ => by_fibre w two hp grid anchor hx xp sub

#print axioms by_fibre
#print axioms by_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
