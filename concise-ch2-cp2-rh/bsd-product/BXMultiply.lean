import BXProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c x y z u v t : X}

/-- A prime exhausted on the left cannot occur on the coprime
    right side. Reattach its full block after combining the tails.
    Both products are reassociated without cancelling a coefficient. -/
theorem bx_multiply (w : rw_marked Q e o f M D P)
    (left : BXProduct Q e o c x u) (right : BXProduct Q e o c y v)
    (cop : CountCoprime Q e o x y) (xy : am_mul Q e o x y z)
    (uv : am_mul Q e o u v t) : BXProduct Q e o c z t := by
  have hy := (bx_input w right).1
  refine (bx_induct left (fun a i => Aligned Q e i ∧
    ∀ b j, CountCoprime Q e o a y → am_mul Q e o a y b → am_mul Q e o i v j →
      BXProduct Q e o c b j) ?_ ?_).2 z t cop xy uv
  · intro a i ae ie
    refine ⟨cd_axis w (count_move w (count_one w) (am_rev ie)),?_⟩
    intro b j _ ay iv
    exact bx_move w right (am_congr w am_one_left ay (am_rev ae) am_refl)
      (am_congr w am_one_left iv (am_rev ie) am_refl)
  intro p k d a b r i j block loc _ ih ri
  refine ⟨am_closed w ri ih.1,?_⟩
  intro m l byCop byMul jv
  obtain ⟨hd,_,_,_,_,pd,_⟩ := bx_block_info w block
  obtain ⟨hp,nk,pow,ha,pa,da⟩ := block
  have ab : CountDvd Q e o a b := ⟨d,hd,aq_comm w da (cd_axis w ha)⟩
  have tail : CountCoprime Q e o a y :=
    fun q hq qa qy => byCop q hq (cd_trans w qa ab) qy
  have pb := cd_trans w pd (show CountDvd Q e o d b from ⟨a,ha,da⟩)
  have py : ¬ CountDvd Q e o p y := fun div => hp.2.2.1 (byCop p hp.1 pb div)
  obtain ⟨s,hs,ay⟩ := cd_mul w ha hy
  obtain ⟨_,iv,_⟩ := am_total w ih.1 v
  have ps : ¬ CountDvd Q e o p s := fun div =>
    py ((count_euclid w hp ha hy ay div).resolve_left pa)
  exact bx_push ⟨hp,nk,pow,hs,ps,bhc_assoc w da ay byMul⟩ loc
    (ih.2 s _ tail ay iv) (bhc_assoc w ri iv jv)

#print axioms bx_multiply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
