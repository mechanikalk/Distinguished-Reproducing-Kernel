import BKBase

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

theorem bk_stride (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    BOData Q e o (BKStride Q e o F m) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx nx
    rcases cd_decide w hm hx with ⟨d,hd,md⟩|no
    · obtain ⟨u,du⟩ := data.1 d hd (fun z => nx ((am_zero w md).mpr (.inr z)))
      exact ⟨u,.inl ⟨d,hd,md,du⟩⟩
    exact ⟨o,.inr ⟨no,am_refl⟩⟩
  · rintro x v hx nx (⟨d,hd,md,dv⟩|⟨_,vo⟩)
    · exact data.2.1 d v hd (fun z => nx ((am_zero w md).mpr (.inr z))) dv
    exact .inl (rc_null vo)
  rintro x y u v hx nx xy (⟨a,ha,ma,au⟩|⟨no,uo⟩) (⟨b,hb,mb,bv⟩|⟨miss,vo⟩)
  · exact data.2.2 a b u v ha (fun z => nx ((am_zero w ma).mpr (.inr z)))
      ((am_cancel w nm ma mb).mpr xy) au bv
  · exact (miss ⟨a,ha,am_move w ma am_refl am_refl xy⟩).elim
  · exact (no ⟨b,hb,am_move w mb am_refl am_refl (am_rev xy)⟩).elim
  exact am_trans uo (am_rev vo)

theorem bk_column (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BOData Q e o (fun m v => BKStride Q e o F m n v) := by
  refine ⟨fun _ hm nm => (bk_stride w data hm nm).1 n hn nn,
    fun _ _ hm nm => (bk_stride w data hm nm).2.1 n _ hn nn,?_⟩
  intro a b u v ha na ab left right
  refine (bk_stride w data ha na).2.2 n n u v hn nn am_refl left ?_
  rcases right with ⟨d,hd,bd,dv⟩|⟨no,vo⟩
  · exact .inl ⟨d,hd,am_move w bd (am_rev ab) am_refl am_refl,dv⟩
  exact .inr ⟨fun hit => no (cd_move w hit ab am_refl),vo⟩

#print axioms bk_stride
#print axioms bk_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
