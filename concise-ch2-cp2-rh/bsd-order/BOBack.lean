import BOCompare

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

/-- If the last row is always read, equality of outputs at all endpoints
    already implies equality of the observations. The divisor used to
    filter a scan can depend on its endpoint. -/
theorem bo_back (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (out : BOData Q e o G)
    (same : ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      ∃ d, rc_count Q e o d ∧ CountDvd Q e o n d ∧
        ∀ s t, BOScan Q e o F d n s → BOScan Q e o G d n t → SameRow Q s t) :
    BOAgree Q e o F G := by
  intro n u v hn nn left right
  refine row_count_descent w (fun x => ∀ u v, ¬ SameRow Q x o → F x u → G x v →
    SameRow Q u v) ?_ hn u v nn left right
  intro b hb ih r t nb l h
  obtain ⟨a,ha,ab⟩ := (rc_cases hb).resolve_left nb
  obtain ⟨d,hd,bd,agree⟩ := same b hb nb
  obtain ⟨j,fst⟩ := bo_exists w src hd ha
  obtain ⟨k,snd⟩ := bo_exists w out hd ha
  have jk : SameRow Q j k := by
    refine bo_prefix w am_refl ?_ fst snd am_refl
    rintro x y s z hx nx ⟨c,hc,xc⟩ xy fx gy
    obtain ⟨m,cm⟩ := (an_group w).reversible.toProbeSum.total c e
    have xb : Smaller Q e o x b := ⟨m,rc_succ hc cm,roc_live w hc cm,az_rotate w xc cm ab⟩
    obtain ⟨p,gx⟩ := out.1 x hx nx
    exact am_trans (ih x hx xb s p nx fx gx) (out.2.2 x y p z hx nx xy gx gy)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,jr⟩ := plus j r
  obtain ⟨y,kt⟩ := plus k t
  have xy := agree x y (bo_next ha fst ab (.inl ⟨bd,r,l,jr⟩))
    (bo_next ha snd ab (.inl ⟨bd,t,h,kt⟩))
  exact (an_group w).cancel ((ag_rows w jk am_refl am_refl).mp jr) kt xy

theorem bo_div_iff (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) :
    BOAgree Q e o (BODiv Q e o F) (BODiv Q e o G) ↔ BOAgree Q e o F G :=
  ⟨fun same => bo_back w src out (fun n hn nn =>
    ⟨n,hn,cd_self w hn,fun s t => same n s t hn nn⟩),
    fun eq _ _ _ _ _ => bo_forward w out eq⟩

theorem bo_sum_iff (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) :
    BOAgree Q e o (BOScan Q e o F o) (BOScan Q e o G o) ↔ BOAgree Q e o F G :=
  ⟨fun same => bo_back w src out (fun n hn nn =>
    ⟨o,rc_null am_refl,cd_zero w hn am_refl,fun s t => same n s t hn nn⟩),
    fun eq _ _ _ _ _ => bo_forward w out eq⟩

theorem bo_total_iff (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) :
    BOAgree Q e o (BOTotal Q e o F) (BOTotal Q e o G) ↔ BOAgree Q e o F G :=
  (bo_sum_iff w (bo_sum_data w src) (bo_sum_data w out)).trans (bo_sum_iff w src out)

#print axioms bo_back
#print axioms bo_div_iff
#print axioms bo_sum_iff
#print axioms bo_total_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
