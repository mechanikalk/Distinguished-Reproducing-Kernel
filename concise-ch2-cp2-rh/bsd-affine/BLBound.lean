import BLBoundRoots

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B p m c s d : X} {H : X → X → Prop}

/-- Deleting any set of cells leaves at most two ordinates at each
    of the p abscissas. No choice of marks or good reduction is needed. -/
theorem bl_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (scan : CountRead Q e o (BVLeft Q e o A B p H) m c s)
    (pp : IntrinsicSum Q p p d) : Within Q e o c d := by
  have grid := bq_grid w hp.1 hp.2.1 sq
  obtain ⟨n,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine (bq_pack (V:=fun t x => ∃ y, BQCell Q e o p t x y)
    w two hp.1 hp.1 pp scan ?_ ?_ ?_ ?_).1
  · rintro t x y _ ⟨u,cu⟩ ⟨v,cv⟩
    exact (bq_cell_unique w hp.1 cu cv am_refl).1
  · rintro t x y ⟨u,l,le,div⟩ xy
    exact ⟨u,l,le,residue_move w div xy⟩
  · rintro t ⟨ht,nt,tm,_⟩
    obtain ⟨x,y,hx,_,xp,_,cell,_⟩ := grid.1 t ht nt tm
    exact ⟨x,hx,xp,y,cell⟩
  intro x hx xp F sub j l read
  have row (t : X) (seen : BQSeen Q e o F m t) :
      ∃ y, rc_count Q e o y ∧ Smaller Q e o y p ∧ BUProbe Q e o A B p x y ∧
        BQCell Q e o p t x y ∧
        ∀ r v, SameRow Q y v → BQCell Q e o p r x v → SameRow Q t r := by
    obtain ⟨⟨ht,nt,tm,hit,_⟩,y,cell⟩ := sub t seen
    obtain ⟨_,_,_,hu,_,⟨b,hb,nb,ub⟩,_,single⟩ := grid.1 t ht nt tm
    have uy := (single t x y am_refl cell).2
    have hy := count_move w hu uy
    have yp : Smaller Q e o y p := ⟨b,hb,nb,(ag_rows w uy am_refl am_refl).mp ub⟩
    obtain ⟨_,_,_,_,_,index⟩ := grid.2 x y hx hy xp yp
    refine ⟨y,hy,yp,(bu_cell w hA hB hp cell).mp hit,cell,?_⟩
    exact fun r v yv other => am_trans (am_rev (index t x y am_refl am_refl cell))
      (index r x v am_refl yv other)
  refine ⟨(bq_few w two read ?_).1,fun eq => (read_no_back w xp
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩).elim⟩
  intro a b r ha hb hr ab ar br
  obtain ⟨u,hu,up,one,_,fromU⟩ := row a ha
  obtain ⟨v,hv,vp,other,cv,fromV⟩ := row b hb
  obtain ⟨z,hz,zp,last,cz,_⟩ := row r hr
  have uv := (bl_bound_roots w hA hB hp hx hu hv up vp one other).resolve_left
    (fun eq => ab (fromU b v eq cv))
  have uz := (bl_bound_roots w hA hB hp hx hu hz up zp one last).resolve_left
    (fun eq => ar (fromU r z eq cz))
  exact br (fromV r z ((an_group w).cancel uv uz am_refl) cz)

#print axioms bl_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
