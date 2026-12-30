import BLData
import BLFold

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- The last spacing contributes the weight itself. -/
theorem bl_end (w : rw_marked Q e o f M D P)
    (unit : F e e) (coeff : BOData Q e o G) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (gn : G n u) : BLTerm Q e o F G n n u :=
  ⟨u,e,gn,.inl ⟨e,count_one w,am_one_right w (cd_axis w hn),unit⟩,
    am_one_right w (am_star_axis w (whole_real w (coeff.2.1 n u hn nn gn)))⟩

theorem bl_reproduce (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) : BLReturn Q e o F (BLWeight Q e o F) := by
  intro n t hn nn read
  have coeff := bl_data w data
  obtain ⟨v,got⟩ := coeff.1 n hn nn
  obtain ⟨a,s,ha,an',first,sv⟩ := bl_last got
  have last := bl_end w unit coeff hn nn got
  exact bk_same w (bl_cols w data coeff hn nn) read
    (bo_next ha first an' (.inl ⟨cd_zero w hn am_refl,v,last,sv⟩))

/-- Any normalized return determines the same weights on all positive
    counts, without a choice of representatives for the rows. -/
theorem bl_unique (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (unit : F e e) (coeff : BOData Q e o G) (ret : BLReturn Q e o F G) :
    BOAgree Q e o G (BLWeight Q e o F) := by
  intro n u v hn nn gn hit
  refine row_count_descent w (fun x => ∀ u v, ¬ SameRow Q x o →
    G x u → BLWeight Q e o F x v → SameRow Q u v) ?_ hn u v nn gn hit
  intro x hx ih r t nx gr wt
  obtain ⟨a,s,ha,ax,scan,st⟩ := bl_last wt
  obtain ⟨j,first⟩ := bo_exists w (bl_cols w data coeff hx nx) (rc_null am_refl) ha
  have js : SameRow Q j s := by
    refine bo_prefix w am_refl ?_ first scan am_refl
    intro i k u v hi ni ia ik left right
    refine bl_match w data hi ni hx nx ik am_refl ?_ left right
    intro b c gb wc
    obtain ⟨z,wz⟩ := (bl_data w data).1 i hi ni
    exact am_trans (ih i hi (bl_before w ia ax) b z ni gb wz)
      (bl_single w data hi ni ik wz wc)
  obtain ⟨p,jr⟩ := (an_group w).reversible.toProbeSum.total j r
  have px := ret x p hx nx (bo_next ha first ax (.inl ⟨cd_zero w hx am_refl,r,
    bl_end w unit coeff hx nx gr,jr⟩))
  exact (an_group w).cancel ((ag_rows w js am_refl am_refl).mp jr) st px

#print axioms bl_end
#print axioms bl_reproduce
#print axioms bl_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
