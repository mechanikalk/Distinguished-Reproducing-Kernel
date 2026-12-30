import BTLabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p x y z t k l : X}

/-- A label from the first scan gives a square root of y. In the
    second scan the root of xy is the original input multiplied by x. -/
theorem bt_label_out (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (xy : am_mul Q e o x y z)
    (ky : CongruentCount Q e o p k y) (hit : BTLabel Q e o p x t k) :
    BTRoot Q e o p y ∨ BTRoot Q e o p z := by
  obtain ⟨r,b,hr,_,rr,step⟩ := hit
  rcases step with ⟨_,bk⟩|⟨_,c,_,_,xb,ck⟩
  · exact .inl ⟨r,b,hr,rr,residue_trans w hp.1 bk ky⟩
  have cy := residue_trans w hp.1 ck ky
  have hc := (residue_counts w hp.1 cy).1
  obtain ⟨s,hs,xr⟩ := cd_mul w hx hr
  obtain ⟨d,_,xc⟩ := cd_mul w hx hc
  obtain ⟨_,_,xx⟩ := cd_mul w hx hx
  have ss := aq_quad w xx rr xr xr (am_compose w xx xb xc)
  exact .inr ⟨s,d,hs,ss,residue_mul_right w hp.1 hp.2.1 cy hx
    (aq_comm w xc (cd_axis w hc)) (aq_comm w xy (cd_axis w hy))⟩

theorem bt_label_move (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hit : BTLabel Q e o p x t k) (kl : SameRow Q k l) : BTLabel Q e o p x t l := by
  have move {a : X} (ak : CongruentCount Q e o p a k) : CongruentCount Q e o p a l :=
    residue_trans w hp.1 ak (residue_of_row w hp.1 hp.2.1 (residue_counts w hp.1 ak).2 kl)
  obtain ⟨r,b,hr,rp,rr,step⟩ := hit
  refine ⟨r,b,hr,rp,rr,?_⟩
  rcases step with ⟨re,bk⟩|⟨m,c,pr,me,xb,ck⟩
  · exact .inl ⟨re,move bk⟩
  exact .inr ⟨m,c,pr,me,xb,move ck⟩

#print axioms bt_label_out
#print axioms bt_label_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
