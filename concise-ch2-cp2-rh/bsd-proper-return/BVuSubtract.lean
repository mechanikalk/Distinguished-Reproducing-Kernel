import BVuSplit
import BPContact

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

/-- Subtract two calculations before taking any crossings. At each
    stage subtract the two thin terms on their common tail, and pass
    the difference of the remaining rows through the same divisor test. -/
theorem bvu_sub (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) (data : BOData Q e o R)
    (sub : BGeAdd Q e o R G F) (left : BVuBack Q e o F) (right : BVuBack Q e o G) :
    BVuBack Q e o R := by
  refine right (fun Y => ∀ V W, BOData Q e o V → BOData Q e o Y → BOData Q e o W →
    BGeAdd Q e o W Y V → BVuBack Q e o V → BVuBack Q e o W) ?_ ?_
    F R src out data sub left
  · intro Y dy small V W dv _ dw wy old
    obtain ⟨S,T,ds,dt,st,thin,tail⟩ := bvu_split w old
    obtain ⟨U,du,uy⟩ := bge_sub w dt dy
    have rem := (bin_thin w dy du dt
      (fun n x y z hn nn nx ny nz => an_swap w (uy n y x z hn nn ny nx nz)) small).mpr thin
    refine bvu_step ds du dw ?_ rem tail
    intro n s u r hn nn ns nu nr
    obtain ⟨t,nt⟩ := dt.1 n hn nn
    obtain ⟨y,ny⟩ := dy.1 n hn nn
    obtain ⟨v,nv⟩ := dv.1 n hn nn
    obtain ⟨z,sz⟩ := (an_group w).reversible.toProbeSum.total s u
    have zy := defect_assoc w sz (uy n u y t hn nn nu ny nt) (st n s t v hn nn ns nt nv)
    have zr := (an_group w).cancel (an_swap w zy)
      (an_swap w (wy n r y v hn nn nr ny nv)) am_refl
    exact (ag_rows w am_refl am_refl zr).mp sz
  intro A' B' Y da db _ ab small ih V W dv dy dw wy old
  obtain ⟨S,T,ds,dt,st,thin,tail⟩ := bvu_split w old
  obtain ⟨I,di,ia⟩ := bge_sub w ds da
  obtain ⟨U,du,ub⟩ := bge_sub w dt db
  have rem := (bin_thin w db du dt
    (fun n x y z hn nn nx ny nz => an_swap w (ub n y x z hn nn ny nx nz)) small).mpr thin
  have back := ih _ _ (bo_repeat_data w ds) (bo_repeat_data w da) (bo_repeat_data w di)
    (bpg_div_add w di da ds ia) tail
  refine bvu_step di du dw ?_ rem back
  intro n i u r hn nn ni nu nr
  obtain ⟨a,na⟩ := da.1 n hn nn
  obtain ⟨b,nb⟩ := db.1 n hn nn
  obtain ⟨y,ny⟩ := dy.1 n hn nn
  obtain ⟨s,ns⟩ := ds.1 n hn nn
  obtain ⟨t,nt⟩ := dt.1 n hn nn
  obtain ⟨v,nv⟩ := dv.1 n hn nn
  obtain ⟨z,iz⟩ := (an_group w).reversible.toProbeSum.total i u
  have zy := bp_grid w (ia n i a s hn nn ni na ns) (ub n u b t hn nn nu nb nt)
    (st n s t v hn nn ns nt nv) iz (ab n a b y hn nn na nb ny)
  have zr := (an_group w).cancel (an_swap w zy)
    (an_swap w (wy n r y v hn nn nr ny nv)) am_refl
  exact (ag_rows w am_refl am_refl zr).mp iz

#print axioms bvu_sub
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
