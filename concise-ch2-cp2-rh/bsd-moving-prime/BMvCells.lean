import BMvBase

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

/-- The retained cells themselves supply the prime coefficient used
    in the signed correction. No coefficient or additional mask is
    an input to this reading. -/
def BMvRead (Q : X → X → Prop) (e o A B p i : X) (F G : X → X → Prop) (n u : X) : Prop :=
  ∃ c r d a x y z, BARead Q e o A B p F c r ∧ IntrinsicSum Q c i d ∧ IntrinsicSum Q d a p ∧
    BOTotal Q e o G n x ∧ BKAt Q e o G n p y ∧ BKAt Q e o (BKStride Q e o G p) n p z ∧
    BEEq Q e o p a x y z u

/-- Even at an exceptional prime for some other list, the actual run
    reduces the count by its length. -/
theorem bmv_cells (w : rw_marked Q e o f M D P)
    (steps : BPySteps Q e o A B h p i C F G)
    (base : BARead Q e o A B p (fun _ _ => False) d r) :
    ∃ c v, BARead Q e o A B p F c v ∧ IntrinsicSum Q c i d := by
  refine steps (fun j _ U _ => ∃ c v, BARead Q e o A B p U c v ∧ IntrinsicSum Q c j d)
    (fun _ jo => ⟨d,r,base,(rc_add_zero w jo).mpr am_refl⟩) ?_
  rintro j k _ _ _ _ _ ⟨c,v,old,cj⟩ jk _ _ ⟨a,s,b,u,_,_,_,first,last,_,be,_⟩ _
  have aj := (ag_rows w (ba_single w old first).1 am_refl am_refl).mp cj
  exact ⟨b,u,last,az_rotate w be (an_swap w jk) aj⟩

theorem bmv_trace (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (steps : BPySteps Q e o A B h p i C F G) (pa : BUCoeff Q e o A B h p a) :
    ∃ c r d, BARead Q e o A B p F c r ∧ IntrinsicSum Q c i d ∧ IntrinsicSum Q d a p := by
  have data := (bu_reading w hA hB mask).1
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨m,d,s,pp,empty,de⟩ := bv_first grid
  obtain ⟨c,r,read,ci⟩ := bmv_cells w steps (show BARead Q e o A B p
    (fun _ _ => False) d s from ⟨m,pp,empty⟩)
  obtain ⟨R,ep⟩ := plus e p
  obtain ⟨u,pu,Nu⟩ := bu_prime w hp hN grid keep ep
  have ua := data.2.2 p p u a hp.1 hp.2.1 am_refl pu pa
  obtain ⟨l,da⟩ := plus d a
  have le := bp_swap w de ((ag_rows w am_refl ua am_refl).mp Nu) da
  exact ⟨c,r,d,read,ci,(ag_rows w am_refl am_refl
    (grp.cancel (an_swap w le) ep am_refl)).mp da⟩

#print axioms BMvRead
#print axioms bmv_cells
#print axioms bmv_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
