import BranchGrowth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Conjugating the two coordinates reverses the pairing at the
    very same output. -/
theorem branch_reverse_value (w : rw_marked Q e o f M D P)
    (xu : ∃ a b c d r s,
      am_star Q e o a c ∧ am_star Q e o b d ∧
      am_mul Q e o b f r ∧ IntrinsicSum Q a r x ∧
      am_mul Q e o d f s ∧ IntrinsicSum Q c s u) (yv : ∃ a b c d r s,
      am_star Q e o a c ∧ am_star Q e o b d ∧
      am_mul Q e o b f r ∧ IntrinsicSum Q a r y ∧
      am_mul Q e o d f s ∧ IntrinsicSum Q c s v)
    (xy : ap_value Q e o x y a) : ap_value Q e o v u a := by
  obtain ⟨b,c,i,j,r,s,bi,cj,cr,br,js,is'⟩ := xu
  obtain ⟨d,g,k,l,h,p,dk,gl,gh,dh,lp,kp⟩ := yv
  obtain ⟨m,bk,_⟩ := am_total w (am_star_axis w bi) k
  obtain ⟨n,cl,_⟩ := am_total w (am_star_axis w cj) l
  obtain ⟨z,mn⟩ := (an_group w).reversible.toProbeSum.total m n
  have za := ap_unique w (ap_formula w br cr dh gh dk gl bk cl mn) xy
  exact ap_compat w (ap_formula w kp lp is' js (am_star_rev w bi) (am_star_rev w cj)
    (aq_comm w bk (am_star_axis w (am_star_rev w dk)))
    (aq_comm w cl (am_star_axis w (am_star_rev w gl))) mn) am_refl am_refl za

/-- The same mirror implements transposition on every table. -/
theorem branch_mirror (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    let J := fun x u => ∃ a b c d r s,
        am_star Q e o a c ∧ am_star Q e o b d ∧
        am_mul Q e o b f r ∧ IntrinsicSum Q a r x ∧
        am_mul Q e o d f s ∧ IntrinsicSum Q c s u
    J e e ∧ J o o ∧ J f f ∧
    (∀ x, ∃ u, J x u) ∧ (∀ x u, J x u → J u x) ∧
    (∀ a, Aligned Q e a → ∀ b, J a b ↔ am_star Q e o a b) ∧
    ∀ x y u v, J x u → J y v →
      (SameRow Q x y ↔ SameRow Q u v) ∧ (Q x y ↔ Q u v) ∧
      (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) ∧
      ∀ R, SameViews Q R → (R x y ↔ R v u) := by
  intro J
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have axis {a b : X} (ab : am_star Q e o a b) : J a b := by
    exact ⟨a,o,b,o,o,o,ab,am_star_zero,am_zero_left,(zero a).2,am_zero_left,(zero b).2⟩
  have ff : J f f :=
    ⟨o,e,o,e,f,f,am_star_zero,am_star_one,am_one_left,(zero f).1,am_one_left,(zero f).1⟩
  have total (x : X) : ∃ u, J x u := by
    obtain ⟨a,b,r,ra,rb,br,ar⟩ := av_coordinates w x
    obtain ⟨c,_,ac,_⟩ := am_star_total w ra
    obtain ⟨d,rd,bd,_⟩ := am_star_total w rb
    obtain ⟨s,ds,_⟩ := am_total w rd f
    obtain ⟨u,cs⟩ := (an_group w).reversible.toProbeSum.total c s
    exact ⟨u,a,b,c,d,r,s,ac,bd,br,ar,ds,cs⟩
  have back {x u : X} (h : J x u) : J u x := by
    obtain ⟨a,b,c,d,r,s,ac,bd,br,ar,ds,cs⟩ := h
    exact ⟨c,d,a,b,s,r,am_star_rev w ac,am_star_rev w bd,ds,cs,br,ar⟩
  have value {x y u v : X} (xu : J x u) (yv : J y v) (a : X) :
      ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    ⟨branch_reverse_value w xu yv,branch_reverse_value w
      (back yv) (back xu)⟩
  have contact {x y u v : X} (xu : J x u) (yv : J y v) : Q x y ↔ Q u v :=
    (branch_entry w ee _ _).trans ((value xu yv e).trans
      ((branch_entry w ee _ _).symm.trans ⟨w.1 _ _,w.1 _ _⟩))
  have rows {x y u v : X} (xu : J x u) (yv : J y v) (xy : SameRow Q x y) :
      SameRow Q u v := by
    intro t
    obtain ⟨s,ts⟩ := total t
    have st := back ts
    exact (contact xu st).symm.trans ((xy s).trans (contact yv st))
  refine ⟨axis am_star_one,axis am_star_zero,ff,
    total,fun _ _ => back,?_,?_⟩
  · intro a ha b
    refine ⟨?_,axis⟩
    intro ab
    obtain ⟨c,_,ac,_⟩ := am_star_total w ha
    exact am_star_move w ac am_refl (rows (axis ac) ab am_refl)
  intro x y u v xu yv
  have cells (z : X) : K x y z ↔ K v u z := by
    refine (k x y z).trans (Iff.trans ?_ (k v u z).symm)
    constructor
    · rintro ⟨a,p,h⟩
      exact ⟨a,(value xu yv a).mp p,h⟩
    rintro ⟨a,p,h⟩
    exact ⟨a,(value xu yv a).mpr p,h⟩
  have dual (z : X) : L x y z ↔ L v u z := by
    refine (l x y z).trans (Iff.trans ?_ (l v u z).symm)
    constructor
    · rintro ⟨a,b,c,p,h⟩
      exact ⟨a,b,c,(value xu yv a).mp p,h⟩
    rintro ⟨a,b,c,p,h⟩
    exact ⟨a,b,c,(value xu yv a).mpr p,h⟩
  refine ⟨⟨rows xu yv,rows (back xu) (back yv)⟩,
    contact xu yv,cells,dual,?_⟩
  intro R r
  obtain ⟨i,hit⟩ := (branch_identify w ee r).1
  obtain ⟨_,b,_,_,_,level,_⟩ := branch_level w ee r hit
  exact (level x y).trans ((value xu yv b).trans (level v u).symm)

#print axioms branch_reverse_value
#print axioms branch_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
