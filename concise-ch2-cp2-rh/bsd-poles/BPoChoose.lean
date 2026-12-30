import BPoBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f n s x y A B : X}

/-- When the remaining denominator still contains n, take one copy
    across to x. The numerator survives the divisibility test. -/
theorem bpo_either (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (rx : ZRational Q e o x) :
    BPoAt Q e o n n x ∨ BPoClear Q e o n x := by
  rcases bpo_parity w prime rx with ⟨b,a,hb,bx,ha,oa⟩|⟨b,a,hb,ob,bx,ha,_⟩
  · rcases bpo_decide w prime hb with ⟨k,hk,nk⟩|ob
    · obtain ⟨u,nx,_⟩ := am_total w (cd_axis w prime.1) x
      have kn := aq_comm w nk (am_star_axis w (whole_real w hk))
      exact .inl ⟨u,k,a,nx,hk,bhc_assoc w kn nx bx,ha,oa⟩
    exact .inr ⟨b,a,hb,ob,bx,ha⟩
  exact .inr ⟨b,a,hb,ob,bx,ha⟩

theorem bpo_member (w : rw_marked Q e o f M D P)
    (list : BVList Q e o A B s F) (hit : F x y) : BUPoint Q e o A B x y := by
  refine list (fun _ G => G x y → BUPoint Q e o A B x y)
    (fun _ _ bad => bad.elim) ?_ hit
  rintro _ _ _ _ _ ih _ pt _ (old|⟨xu,yv⟩)
  · exact ih old
  exact bcu_move w pt (am_rev xu) (am_rev yv)

/-- Combining the clearings of the earlier positions and the new one
    keeps the product indivisible by n. The other branch returns a
    marked pair with an actual witness at n. -/
theorem bpo_choose (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (list : BVList Q e o A B s F) :
    (∃ x y, F x y ∧ BPoAt Q e o n n x) ∨
    ∃ d, Whole Q e o d ∧ ¬ BPEven Q e o n d ∧
      ∀ x y, F x y → ∃ a, am_mul Q e o d x a ∧ Whole Q e o a := by
  refine list (fun _ G => (∃ x y, G x y ∧ BPoAt Q e o n n x) ∨
    ∃ d, Whole Q e o d ∧ ¬ BPEven Q e o n d ∧
      ∀ x y, G x y → ∃ a, am_mul Q e o d x a ∧ Whole Q e o a) ?_ ?_
  · exact fun _ _ => .inr ⟨e,.inl (count_one w),bp_odd_one w prime,fun _ _ bad => bad.elim⟩
  intro i j G u v ih _ pt _
  rcases ih with ⟨x,y,xy,pole⟩|⟨d,hd,od,clear⟩
  · exact .inl ⟨x,y,.inl xy,pole⟩
  rcases bpo_either w prime pt.1 with pole|⟨b,a,hb,ob,bu,ha⟩
  · exact .inl ⟨u,v,.inr ⟨am_refl,am_refl⟩,pole⟩
  have rd := am_star_axis w (whole_real w hd)
  have rb := am_star_axis w (whole_real w hb)
  obtain ⟨k,db,_⟩ := am_total w rd b
  refine .inr ⟨k,whole_mul w hd hb db,bp_odd_product w prime hd hb od ob db,?_⟩
  rintro x y (old|⟨xu,_⟩)
  · obtain ⟨c,dx,hc⟩ := clear x y old
    obtain ⟨t,bc,_⟩ := am_total w rb c
    exact ⟨t,am_compose w (aq_comm w db rb) dx bc,whole_mul w hb hc bc⟩
  obtain ⟨t,da,_⟩ := am_total w rd a
  exact ⟨t,am_move w (am_compose w db bu da) am_refl (am_rev xu) am_refl,whole_mul w hd ha da⟩

#print axioms bpo_either
#print axioms bpo_member
#print axioms bpo_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
