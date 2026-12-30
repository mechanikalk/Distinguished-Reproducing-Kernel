import BNpTail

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

/-- The unbounded charge is witnessed by an actual negative reading. -/
theorem bnp_live (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (mass : BAUnbounded Q e o F) :
    ∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ F d x ∧ Smaller Q e o x o := by
  obtain ⟨n,hn,all⟩ := mass e (count_one w)
  obtain ⟨⟨l,hl,nl,cover⟩,bounds⟩ := all n hn (bo_inside w)
  obtain ⟨⟨v,scan⟩,bound⟩ := bounds l hl nl cover
  obtain ⟨g,hg,lg⟩ := bound l v am_one_left scan
  have nv : ¬ SameRow Q v o := fun vo => nl (ro_proper w (roc_nonnegative w hl)
    (roc_nonnegative w hg) ((ag_rows w am_refl am_refl vo).mp lg)).1
  let Hit := ∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ F d x ∧ Smaller Q e o x o
  refine (scan (fun _ s => ¬ SameRow Q s o → Hit) (fun _ _ _ so no => (no so).elim) ?_) nv
  intro i d u s hi ih id' step ns
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨_,a,⟨ha,x,dx,sign⟩,ua⟩ := step.resolve_right (fun bad => bad.1 (cd_zero w hd am_refl))
  have ho : rc_count Q e o o := rc_null am_refl
  rcases bsp_compare w ho (data.2.1 _ _ hd nd dx) with ⟨b,hb,ob⟩|neg
  · apply ih
    intro uo
    have ao : SameRow Q a o := by
      rcases sign with ⟨_,ao⟩|⟨y,z,ly,dz,yz⟩
      · exact ao
      have hy := count_mul w hl (count_add w ho hb ob) ly
      have hz := count_mul w hd ha dz
      have zo := (ro_proper w (roc_nonnegative w hy) (roc_nonnegative w hz) yz).2
      exact ((am_zero w dz).mp zo).resolve_left nd
    exact ns (am_trans (am_rev ((rc_add_zero w ao).mp ua)) uo)
  exact ⟨d,x,hd,nd,dx,neg⟩

/-- Recover the prime in the common cut from each negative reading.
    Its exponent can change when passing back through the earlier layers. -/
theorem bnp_support (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (read : BNpOnly Q e o (BSpRough Q e o t G) d x) (neg : Smaller Q e o x o) :
    ∃ p r, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
      rpow_at Q e o p r d ∧ ¬ SameRow Q r o ∧ G d x ∧ BSpSame Q e o F i p := by
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w neg
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev xo)⟩
  obtain ⟨⟨p,r,hp,pow,nr⟩,rest⟩ := read.resolve_right (fun bad => nx bad.2)
  obtain ⟨keep,dx⟩ := rest.resolve_left (fun bad => nx bad.2)
  have pd := (multiplicity_support w hp ((multiplicity_power w hp pow p).1 am_refl)).mpr nr
  exact ⟨p,r,hp,keep p hp pd,pow,nr,dx,bsp_same w src one path hp ⟨r,d,x,pow,nr,dx,neg⟩⟩

#print axioms bnp_live
#print axioms bnp_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
