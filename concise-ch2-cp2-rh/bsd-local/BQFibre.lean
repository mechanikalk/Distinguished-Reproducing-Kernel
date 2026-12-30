import BQFew
import BQGrid
import BQRoots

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


variable {H : X → Prop}

/-- Each index on this abscissa supplies an ordinate below p,
    and repeating that ordinate must repeat the index. -/
theorem bq_observe (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (grid : BQGrid Q e o p m)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
    (seen : BQSeen Q e o (BQHit Q e o p c) m t ∧ ∃ y, BQCell Q e o p t x y) :
    ∃ y, rc_count Q e o y ∧ Smaller Q e o y p ∧ BQPoint Q e o p c x y ∧
      BQCell Q e o p t x y ∧
      ∀ s v, SameRow Q y v → BQCell Q e o p s x v → SameRow Q t s := by
  obtain ⟨⟨ht,nt,tm,hit⟩,y,cell⟩ := seen
  obtain ⟨_,_,_,hy,_,⟨d,hd,nd,vd⟩,_,single⟩ := grid.1 t ht nt tm
  have vy := (single t x y am_refl cell).2
  have count := count_move w hy vy
  have yp : Smaller Q e o y p := ⟨d,hd,nd,(ag_rows w vy am_refl am_refl).mp vd⟩
  obtain ⟨_,_,_,_,_,index⟩ := grid.2 x y hx count xp yp
  refine ⟨y,count,yp,(bq_hit w hp.1 cell).mp hit,cell,?_⟩
  exact fun s v yv other => am_trans (am_rev (index t x y am_refl am_refl cell))
    (index s x v am_refl yv other)

/-- Two hits require opposite ordinates. A third must repeat a row.
    Over the negative of two, even the second hit is impossible. -/
theorem bq_fibre (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (cube : hs_cube Q e o n c)
    (hp : CountPrime Q e o p) (grid : BQGrid Q e o p m)
    (kn : IntrinsicSum Q k n p) (hx : rc_count Q e o x) (xp : Smaller Q e o x p)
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
  apply result.2
  intro i j hi hj
  obtain ⟨u,hu,up,one,_,fromU⟩ := row i hi
  obtain ⟨v,hv,vp,other,cv,_⟩ := row j hj
  have xn := (ag_rows w xk am_refl am_refl).mpr kn
  have uo := bq_blank w hp hx hu up one two cube xn
  have vo := bq_blank w hp hx hv vp other two cube xn
  exact fromU j v (am_trans uo (am_rev vo)) cv

#print axioms bq_observe
#print axioms bq_fibre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
