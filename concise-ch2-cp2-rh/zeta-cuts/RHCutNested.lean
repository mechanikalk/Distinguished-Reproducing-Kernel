import RHCutInterval

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Iterating the successor comparison works for every internal
    difference count, without an externally indexed sequence. -/
theorem cut_nested (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (one : CutInterval Q e o K k j n s h) (two : CutInterval Q e o K k j m t g)
    (cd : rc_count Q e o d) (nd : IntrinsicSum Q n d m) :
    WindowLe Q e o s t ∧ WindowLe Q e o g h := by
  obtain ⟨cn,pn,_⟩ := cut_data w kval one
  refine rc_induct cd (fun d => ∀ m t g, CutInterval Q e o K k j m t g → IntrinsicSum Q n d m →
    WindowLe Q e o s t ∧ WindowLe Q e o g h) ?_ ?_ m t g two nd
  · intro _ zero m t g last step
    obtain ⟨st,hg⟩ := cut_same w kval one last ((rc_add_zero w zero).mp step)
    exact ⟨⟨o,ro_zero,(rc_add_zero w am_refl).mpr st⟩,
      o,ro_zero,(rc_add_zero w am_refl).mpr (am_rev hg)⟩
  intro a b ca ih ab m t g last nb
  obtain ⟨u,na⟩ := (an_group w).reversible.toProbeSum.total n a
  have cu := count_add w cn ca na
  have pu := ro_rise w (roc_nonnegative w ca) pn (an_swap w na)
  obtain ⟨v,l,mid⟩ := cut_interval w kval ck cj cu pu.2
  obtain ⟨sv,lh⟩ := ih _ _ _ mid na
  obtain ⟨⟨x,px,vx⟩,y,py,gy⟩ := cut_inside w kval mid last ((rc_add_step w ab na).mp nb)
  exact ⟨window_trans w sv ⟨x,px.1,vx⟩,window_trans w ⟨y,py.1,gy⟩ lh⟩

/-- Cross-comparison at unrelated indices. Every finite lower end
    is strictly less than every upper end. -/
theorem cut_cross (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (one : CutInterval Q e o K k j n s h) (two : CutInterval Q e o K k j m t g) :
    ro_less Q e o s g := by
  obtain ⟨cn,_,_,sh⟩ := cut_data w kval one
  obtain ⟨cm,_,_,tg⟩ := cut_data w kval two
  obtain ⟨d,cd,ord⟩ := rc_distance w cn cm
  rcases ord with nd|md
  · exact cut_raise w (cut_nested w kval ck cj one two cd nd).1 tg
  obtain ⟨_,pd,hd⟩ := (cut_nested w kval ck cj two one cd md).2
  exact gap_raise w pd hd sh

#print axioms cut_nested
#print axioms cut_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
