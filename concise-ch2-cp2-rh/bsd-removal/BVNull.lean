import BVBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p x y z : X}

/-- Clear both differences by the product of the two denominators.
    The prime still misses it, and both numerators are signed multiples. -/
theorem bv_null_common (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : BVNull Q e o p x) (hy : BVNull Q e o p y) :
    ∃ l r s, rc_count Q e o l ∧ ¬ CountDvd Q e o p l ∧
      am_mul Q e o l x r ∧ am_mul Q e o l y s ∧ BPEven Q e o p r ∧ BPEven Q e o p s := by
  obtain ⟨d,b,i,hd,pd,hb,dx,pb⟩ := hx
  obtain ⟨a,c,j,ha,pa,hc,ay,pc⟩ := hy
  obtain ⟨l,hl,da⟩ := cd_mul w hd ha
  have pl : ¬ CountDvd Q e o p l := fun hit =>
    pa ((count_euclid w hp hd ha da hit).resolve_left pd)
  obtain ⟨r,ai,_⟩ := am_total w (cd_axis w ha) i
  obtain ⟨s,dj,_⟩ := am_total w (cd_axis w hd) j
  obtain ⟨u,ab,_⟩ := am_total w (cd_axis w ha) b
  obtain ⟨v,dc,_⟩ := am_total w (cd_axis w hd) c
  exact ⟨l,r,s,hl,pl,am_compose w (aq_comm w da (cd_axis w ha)) dx ai,
    am_compose w da ay dj,⟨u,whole_mul w (.inl ha) hb ab,packet_commute w ab pb ai⟩,
    v,whole_mul w (.inl hd) hc dc,packet_commute w dc pc dj⟩

theorem bv_null_add (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : BVNull Q e o p x) (hy : BVNull Q e o p y)
    (xy : IntrinsicSum Q x y z) : BVNull Q e o p z := by
  obtain ⟨l,_,_,hl,pl,lx,ly,pr,ps⟩ := bv_null_common w hp hx hy
  obtain ⟨t,lz,_⟩ := am_total w (cd_axis w hl) z
  obtain ⟨b,hb,pb⟩ := bp_even_add w pr ps (ag_distrib w xy lx ly lz)
  exact ⟨l,b,t,hl,pl,hb,lz,pb⟩

theorem bv_null_diff (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : BVNull Q e o p x) (hy : BVNull Q e o p y)
    (xz : IntrinsicSum Q x z y) : BVNull Q e o p z := by
  obtain ⟨l,_,_,hl,pl,lx,ly,pr,ps⟩ := bv_null_common w hp hx hy
  obtain ⟨t,lz,_⟩ := am_total w (cd_axis w hl) z
  obtain ⟨b,hb,pb⟩ := bp_even_diff w ps pr (ag_distrib w (an_swap w xz) lz lx ly)
  exact ⟨l,b,t,hl,pl,hb,lz,pb⟩

#print axioms bv_null_common
#print axioms bv_null_add
#print axioms bv_null_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
