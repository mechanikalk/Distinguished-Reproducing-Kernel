import OPNestBlock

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

/-- Two marks with a common nonunit divisor cost just one exclusion.
    Removing both therefore promotes the strict test to a unit return. -/
theorem op_nest_collision {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q)
    (avoid : ∀ k, Smaller Q e o k h → OPNestAvoid Q e o d b S k)
    (sp : S p) (sr : S r) (pr : ¬ SameRow Q p r)
    (pq : OPNestRead Q e o d b p q) (ri : OPNestRead Q e o d b r i)
    (hc : rc_count Q e o c) (ne : ¬ SameRow Q c e)
    (cq : CountDvd Q e o c q) (ci : CountDvd Q e o c i) :
    ∃ s, S s ∧ OPNestRead Q e o d b s e := by
  obtain ⟨T,j,x,drop,rest,jh,_⟩ := op_row_strip w prod sp pq.1.1
  have tr := (drop r).mpr ⟨sr,fun rp => pr (am_rev rp)⟩
  obtain ⟨U,k,y,erase,last,kj,_⟩ := op_row_strip w rest tr ri.1.1
  have sub : ∀ s, U s → S s := fun s us => ((drop s).mp ((erase s).mp us).1).1
  have read : ∀ s, U s → ∃ q, OPNestRead Q e o d b s q :=
    fun s us => pick s (sub s us)
  suffices OPNestAvoid Q e o d b U k by
    obtain ⟨s,us,se⟩ := (op_nest_unit w two last read).mp this
    exact ⟨s,sub s us,se⟩
  intro B a u blocks ok ak
  obtain ⟨C,l,z,more,all,lj,keep,g,cg,gc⟩ := op_nest_threshold_push w blocks ok ak kj hc ne
  obtain ⟨s,t,ss,st,free⟩ := avoid j ⟨e,count_one w,am_one_live w,jh⟩ C l z more all lj
  have ps : ¬ SameRow Q s p := fun eq => free g cg
    (cd_move w cq (am_rev gc) (op_nest_same w two (am_rev eq) pq st))
  have rs : ¬ SameRow Q s r := fun eq => free g cg
    (cd_move w ci (am_rev gc) (op_nest_same w two (am_rev eq) ri st))
  exact ⟨s,t,(erase s).mpr ⟨(drop s).mpr ⟨ss,ps⟩,rs⟩,st,fun a ba => free a (keep a ba)⟩

#print axioms op_nest_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
