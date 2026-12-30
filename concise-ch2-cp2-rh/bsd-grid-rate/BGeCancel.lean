import BGeRel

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

/-- Subtract two measured rows in their original units.
    From b F = a + R and d G = c + S one has
    c b F - a d G = c R - a S. -/
theorem bge_cancel (w : rw_marked Q e o f M D P)
    (df : BOData Q e o F) (dg : BOData Q e o G) (dh : BOData Q e o H)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (cb : am_mul Q e o c b u) (ad : am_mul Q e o a d v)
    (first : BGeRate Q e o a b F) (second : BGeRate Q e o c d G)
    (rel : BGeRel Q e o u v F G H) : BOThin Q e o H := by
  obtain ⟨R,dr,tr,res⟩ := first
  obtain ⟨S,ds,ts,sub⟩ := second
  obtain ⟨I,di,left⟩ := bge_mul w dr (.inl hc)
  obtain ⟨J,dj,right⟩ := bge_mul w ds (.inl ha)
  refine (bin_thin w dj dh di ?_ (brv_scale w ds dj (.inl ha) right ts)).mpr
    (brv_scale w dr di (.inl hc) left tr)
  intro n j h i hn nn nj nh ni
  obtain ⟨x,nx⟩ := df.1 n hn nn
  obtain ⟨y,ny⟩ := dg.1 n hn nn
  obtain ⟨r,nr⟩ := dr.1 n hn nn
  obtain ⟨s,ns⟩ := ds.1 n hn nn
  obtain ⟨l,bl,_⟩ := am_total w (cd_axis w hb) x
  obtain ⟨m,dm,_⟩ := am_total w (cd_axis w hd) y
  obtain ⟨p,cl,_⟩ := am_total w (cd_axis w hc) l
  obtain ⟨q,aq,_⟩ := am_total w (cd_axis w ha) m
  obtain ⟨z,_,ca⟩ := cd_mul w hc ha
  have iz := ag_distrib w (res n x r l hn nn nx nr bl) (left n r i hn nn nr ni) ca cl
  have jz := ag_distrib w (sub n y s m hn nn ny ns dm) (right n s j hn nn ns nj)
    (aq_comm w ca (cd_axis w ha)) aq
  have hq := rel n x y h p q hn nn nx ny nh (am_compose w cb bl cl) (am_compose w ad dm aq)
  obtain ⟨t,hj⟩ := (an_group w).reversible.toProbeSum.total h j
  have ti := (an_group w).cancel (an_swap w (defect_assoc w hj jz hq)) (an_swap w iz) am_refl
  exact an_swap w ((ag_rows w am_refl am_refl ti).mp hj)

/-- When the comparison row is the unit, this is precisely the residual. -/
theorem bge_one (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (rel : BGeRel Q e o u v F (BAOnes Q e) H) :
    BGeResidual Q e o v u F H :=
  fun n x y z hn nn nx ny ux =>
    rel n x e y z v hn nn nx am_refl ny ux (am_one_right w (cd_axis w hv))

#print axioms bge_cancel
#print axioms bge_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
