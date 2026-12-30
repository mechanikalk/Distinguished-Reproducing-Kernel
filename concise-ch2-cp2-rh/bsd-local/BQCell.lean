import BHReturn
import CountProgression
import CountDivisorRead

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


/-- The same two entries as FibrePoint, compared by their return
    remainders at p. Neither the columns nor their trace enters. -/
def BQPoint (Q : X → X → Prop) (e o p c x y : X) : Prop :=
  ∃ a b d, hs_cube Q e o x a ∧ IntrinsicSum Q a c b ∧ am_mul Q e o y y d ∧
    CongruentCount Q e o p b d

/-- CountRead first tests the unit. Split the preceding row into
    remainder and quotient, so the first cell has two blank entries. -/
def BQCell (Q : X → X → Prop) (e o p t x y : X) : Prop :=
  ∃ l, IntrinsicSum Q l e t ∧ CountDivision Q e o p l y x

def BQHit (Q : X → X → Prop) (e o p c t : X) : Prop :=
  ∃ x y, BQCell Q e o p t x y ∧ BQPoint Q e o p c x y

theorem bq_point_move (w : rw_marked Q e o f M D P) (pt : BQPoint Q e o p c x y)
    (xu : SameRow Q x u) (yv : SameRow Q y v) : BQPoint Q e o p c u v := by
  obtain ⟨a,b,d,⟨r,xx,xr⟩,ac,yy,con⟩ := pt
  exact ⟨a,b,d,⟨r,am_move w xx xu xu am_refl,am_move w xr xu am_refl am_refl⟩,
    ac,am_move w yy yv yv am_refl,con⟩

theorem bq_cell_unique (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (left : BQCell Q e o p t x y) (right : BQCell Q e o p s u v)
    (ts : SameRow Q t s) : SameRow Q x u ∧ SameRow Q y v := by
  obtain ⟨a,ae,da⟩ := left
  obtain ⟨b,be,hv,hu,up,r,pv,ru⟩ := right
  have ba := rc_injective w be ae (am_rev ts)
  have db : CountDivision Q e o p a v u :=
    ⟨hv,hu,up,r,pv,(ag_rows w am_refl am_refl ba).mp ru⟩
  have same := residue_unique w hp da db
  exact ⟨same.2,same.1⟩

theorem bq_hit (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (cell : BQCell Q e o p t x y) :
    BQHit Q e o p c t ↔ BQPoint Q e o p c x y := by
  refine ⟨?_,fun h => ⟨x,y,cell,h⟩⟩
  rintro ⟨u,v,other,h⟩
  obtain ⟨ux,vy⟩ := bq_cell_unique w hp other cell am_refl
  exact bq_point_move w h ux vy

theorem bq_hit_move (w : rw_marked Q e o f M D P) (hit : BQHit Q e o p c t)
    (ts : SameRow Q t s) : BQHit Q e o p c s := by
  obtain ⟨x,y,⟨l,le,div⟩,pt⟩ := hit
  exact ⟨x,y,⟨l,(ag_rows w am_refl am_refl ts).mp le,div⟩,pt⟩

#print axioms BQPoint
#print axioms BQCell
#print axioms BQHit
#print axioms bq_point_move
#print axioms bq_cell_unique
#print axioms bq_hit
#print axioms bq_hit_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
