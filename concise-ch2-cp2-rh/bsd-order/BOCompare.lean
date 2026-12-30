import BOData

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X}

theorem bo_inside (w : rw_marked Q e o f M D P) : Within Q e o x x :=
  ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩

/-- To compare two sums it suffices to compare the rows used so far. -/
theorem bo_prefix (w : rw_marked Q e o f M D P) (dk : SameRow Q d k)
    (matchAt : ∀ x y u v, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o x n →
      SameRow Q x y → F x u → G y v → SameRow Q u v)
    (left : BOScan Q e o F d n s) (right : BOScan Q e o G k m t)
    (nm : SameRow Q n m) : SameRow Q s t := by
  refine left (fun x u => Within Q e o x n → ∀ y v, BOScan Q e o G k y v →
    SameRow Q x y → SameRow Q u v) ?_ ?_ (bo_inside w) m t right nm
  · intro x u xo uo _ y v other xy
    rcases bo_cases other with ⟨_,vo⟩|⟨a,_,ha,_,ay,_⟩
    · exact am_trans uo (am_rev vo)
    exact (roc_live w ha ay (am_trans (am_rev xy) xo)).elim
  intro a x j u ha ih ax step bound y v other xy
  rcases bo_cases other with ⟨yo,_⟩|⟨z,l,hz,prev,zy,test⟩
  · exact (roc_live w ha ax (am_trans xy yo)).elim
  have jl := ih (within_trans w ⟨e,count_one w,ax⟩ bound) z l prev (rc_injective w ax zy xy)
  rcases step with ⟨hit,r,fx,add⟩|⟨miss,ju⟩
  · rcases test with ⟨_,b,gy,tot⟩|⟨no,_⟩
    · have rb := matchAt x y r b (rc_succ ha ax) (roc_live w ha ax) bound xy fx gy
      exact (an_group w).single ((ag_rows w jl rb am_refl).mp add) tot
    exact (no (cd_move w hit xy dk)).elim
  rcases test with ⟨hit,_⟩|⟨_,lv⟩
  · exact (miss (cd_move w hit (am_rev xy) (am_rev dk))).elim
  exact am_trans (am_rev ju) (am_trans jl lv)

theorem bo_repeat_data (w : rw_marked Q e o f M D P) (src : BOData Q e o F) :
    BOData Q e o (BODiv Q e o F) :=
  ⟨fun _ hx _ => bo_exists w src hx hx,fun _ _ _ _ => bo_signed w src,
    fun _ _ _ _ _ _ xy a b => bo_prefix w xy
      (fun x y u v hx nx _ => src.2.2 x y u v hx nx) a b xy⟩

theorem bo_sum_data (w : rw_marked Q e o f M D P) (src : BOData Q e o F) :
    BOData Q e o (BOScan Q e o F o) :=
  ⟨fun _ hx _ => bo_exists w src (rc_null am_refl) hx,fun _ _ _ _ => bo_signed w src,
    fun _ _ _ _ _ _ xy a b => bo_prefix w am_refl
      (fun x y u v hx nx _ => src.2.2 x y u v hx nx) a b xy⟩

theorem bo_forward (w : rw_marked Q e o f M D P) (out : BOData Q e o G)
    (agree : BOAgree Q e o F G) (l : BOScan Q e o F d n s) (r : BOScan Q e o G d n t) :
    SameRow Q s t := by
  refine bo_prefix w am_refl ?_ l r am_refl
  intro x y u v hx nx _ xy left right
  obtain ⟨a,mid⟩ := out.1 x hx nx
  exact am_trans (agree x u a hx nx left mid) (out.2.2 x y a v hx nx xy mid right)

#print axioms bo_inside
#print axioms bo_prefix
#print axioms bo_repeat_data
#print axioms bo_sum_data
#print axioms bo_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
