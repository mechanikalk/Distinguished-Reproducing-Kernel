import AbcTriCube
import AbcTriPrefix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {Y V : X}

/-- One input passes all selected lifts through Y. Keep the
    residue modulo a product containing each height just once. -/
def AbcTriReturn (Q : X → X → Prop) (e o k Y V : X) : Prop :=
  ∃ p x y n, rpow_at Q e o Y V p ∧ rc_count Q e o x ∧ Smaller Q e o x p ∧
    am_mul Q e o x x y ∧ IntrinsicSum Q y e n ∧ AbcFullReturn Q e o n ∧
    ∀ K, Within Q e o K Y → AbcTriPick Q e o k K → CountDvd Q e o K n

theorem abc_tri_return (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hV : rc_count Q e o V) (few : AbcTriCount Q e o e k Y V) :
    AbcTriReturn Q e o k Y V := by
  have live : ∀ K, AbcTriPick Q e o k K → ¬ SameRow Q K o := by
    rintro K ⟨_,_,_,_,ht,_⟩
    exact (abc_tri_data w ht).2.1
  obtain ⟨j,u,p,hj,hu,nu,Yp,up,all,R,listed,sep⟩ :=
    abc_selected_product w (AbcTriPick Q e o k) live (fun _ => abc_tri_decide w hk)
      (fun _ _ _ _ eq pick => abc_tri_move w pick eq) hY nY
  have jV : Within Q e o j V := by
    refine few j (fun i c _ _ => R i c) hj ?_ ?_
    · intro i hi ij
      obtain ⟨c,ic,cY,hit⟩ := listed i hi ij
      exact ⟨c,e,c,ic,am_refl,cY,abc_tri_label w hit⟩
    exact fun i l c _ _ d _ _ ic ld cd _ _ => sep i l c d ic ld cd
  obtain ⟨v,YV,hv,_⟩ := abc_power w hY nY hV
  have uv := within_trans w up (abc_index_power w hY nY jV Yp YV)
  obtain ⟨m,ret,pass⟩ := abc_return_prefix w hu
  obtain ⟨a,b,ha,aa,bm⟩ := (abc_return_read w).mp ret
  obtain ⟨q,x,hq,hx,xu,z,uq,zx⟩ := residue_exists w ha hu nu
  have ax := residue_symm (residue_add_multiple w hx hu nu hq uq (an_swap w zx))
  have xv := (abc_order w hv hx).resolve_left (fun vx => read_no_back w xu (within_trans w uv vx))
  obtain ⟨y,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,yn⟩ := (an_group w).reversible.toProbeSum.total y e
  refine ⟨v,x,y,n,YV,hx,xv,xx,yn,(abc_return_read w).mpr ⟨x,y,hx,xx,yn⟩,?_⟩
  intro K KY pick
  have witness := pick
  obtain ⟨_,_,_,_,ht,_⟩ := witness
  obtain ⟨hK,nK,_,_,root⟩ := abc_tri_data w ht
  have Ku := all K hK KY pick
  have Km := (pass K hK nK (divisor_within w hK nu Ku)).mpr root
  exact abc_return_move w hK nK ha hx (crt_restrict w hK nK Ku ax) aa xx bm yn Km

#print axioms AbcTriReturn
#print axioms abc_tri_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
