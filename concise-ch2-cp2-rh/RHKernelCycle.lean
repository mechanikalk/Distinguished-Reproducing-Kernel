import RHKernelDiagonal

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

variable {Y : ι → X}

/-- Product of individually normalized entries of the actual compact
    table. There is no fixed length and no choice of a complex cube root. -/
theorem compact_holonomy (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (path : EdgeWord Q e o α α F)
    (h : CycleProduct Q e o true (fun i => (e,Y i)) F x) :
    ∃ r, hs_cube Q e o x r ∧
      ∀ y, F (Amplitude Q e o (fun i j => K (Y i) (Y j))) y ↔ y = r := by
  obtain ⟨d,n,hd,hn,nd,_,xd⟩ := cycle_cleared w path h
  obtain ⟨a,ha,da⟩ := word_cube w path (Y:=Y) (Z':=fun i _ => Y i) k' hd
  obtain ⟨b,hb,nb⟩ := word_cube w path (Y:=Y) (Z':=fun _ j => Y j) k' hn
  have na := fun z => nd ((hs_cube_zero w da).mp z)
  have ra := (cube_input w da).2
  obtain ⟨r,rx,rr⟩ := denominator_cube w (ad_axis w xd)
  obtain ⟨u,ra',_⟩ := am_total w rr a
  have rb := am_move w ra' am_refl am_refl (cube_same w (hs_cube_product w rx da xd ra') nb)
  obtain ⟨axis,single,pos⟩ := compact_entries w k'
  refine ⟨r,rx,?_⟩
  intro y
  refine (normalized_word (U:=fun i j => K (Y i) (Y j)) w pin path
    (fun i j => axis _ _) (fun i j => single _ _) (fun i => pos _) hb ha).trans ?_
  exact ⟨fun ya => pin (rw_exact pin rr) ((am_cancel w na (aq_comm w ya ra)
    (aq_comm w rb ra)).mpr am_refl),fun eq => by cases eq; exact rb⟩

/-- The reciprocal face has a genuine inverse cube. All the separate
    vertex roots are supplied by the same positive diagonal construction. -/
theorem partner_holonomy (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : EdgeWord Q e o α α F) (ball : ∀ i, rball Q e o (Y i))
    (h : CycleProduct Q e o false (fun i => (e,Y i)) F x) :
    ∃ r t, hs_cube Q e o x r ∧ am_mul Q e o r t e ∧
      ∀ y, F (Amplitude Q e o (fun i j => L (Y i) (Y j))) y ↔ y = t := by
  obtain ⟨d,n,hd,hn,_,_,xd⟩ := cycle_cleared w path h
  obtain ⟨a,ha,u,du,ua⟩ := word_inverse_cube w path (Z':=fun i _ => Y i) l' ball (fun i _ => ball i) hd
  obtain ⟨b,hb,v,nv,vb⟩ := word_inverse_cube w path (Z':=fun _ j => Y j) l' ball (fun _ j => ball j) hn
  obtain ⟨r,xr,rr⟩ := denominator_cube w (ad_axis w xd)
  obtain ⟨_,ru,_⟩ := am_total w rr u
  have rv := am_move w ru am_refl am_refl (cube_same w (hs_cube_product w xr du xd ru) nv)
  have nr : ¬ SameRow Q r o := fun z => (cycle_live w path h).2 ((hs_cube_zero w xr).mp z)
  obtain ⟨t,rt,_,_,inv,_⟩ := am_inverse w rr nr
  obtain ⟨axis,single,pos⟩ := partner_entries w l'
  refine ⟨r,t,xr,inv,?_⟩
  intro y
  refine (normalized_word (U:=fun i j => L (Y i) (Y j)) w pin path
    (fun i j => axis _ _) (fun i j => single _ _) (fun i => pos _ (ball i)) hb ha).trans
      ((inverse_ratio w rv vb ua).trans ?_)
  exact ⟨fun ry => pin (rw_exact pin rt) ((am_cancel w nr ry inv).mpr am_refl),
    fun eq => by cases eq; exact inv⟩

#print axioms compact_holonomy
#print axioms partner_holonomy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
