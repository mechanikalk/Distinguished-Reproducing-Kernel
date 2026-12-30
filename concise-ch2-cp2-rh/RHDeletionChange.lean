import RHDeletionJoint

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

variable {K L : X → X → X → Prop} {g h : X}

/-- Multiplying both coefficients by the same live scalar changes
    neither the action nor its scale on any point. -/
theorem deletion_change (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rp : Aligned Q e p) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (na : ¬ SameRow Q a o) (nc : ¬ SameRow Q c o)
    (cs : am_mul Q e o c a s) (ct : am_mul Q e o c b t) (x y : X) :
    DeletionAction Q e o p a b x y ↔ DeletionAction Q e o p s t x y := by
  obtain ⟨d,j,m,bd,pd,ma,_,gr,_⟩ := deletion_total w pin rp ra rb na
  have rc := ad_axis w cs
  obtain ⟨l,cd,_⟩ := am_total w rc d
  obtain ⟨r,cj,_⟩ := am_total w rc j
  have tl := ag_distrib w bd ct cd cs
  obtain ⟨_,cp,_⟩ := am_total w rc p
  obtain ⟨_,cm,_⟩ := am_total w rc m
  have pl := az_exchange w cp (aq_comm w cp rp) pd cd cj
  have ms := az_exchange w cm (aq_comm w cm (ad_axis w ma)) ma cs cj
  have ns := fun z => ((am_zero w cs).mp z).elim nc na
  exact (gr x y).trans (deletion_graph w (am_closed w cs ra) ns tl pl ms x y).symm

/-- For each live root and reference there is a unique coefficient
    of the deletion and a unique coefficient of the removed multiples. -/
theorem deletion_data (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ra : Aligned Q e a) (ru : Aligned Q e u) (nu : ¬ SameRow Q u o) :
    ∃ b d, Aligned Q e b ∧ IntrinsicSum Q b d a ∧ am_mul Q e o u d a ∧
      ∀ h g, IntrinsicSum Q h g a → am_mul Q e o u g a → h=b ∧ g=d := by
  obtain ⟨d,du⟩ := ap_divide w ru ra nu
  have ud := aq_comm w du ru
  obtain ⟨b,db⟩ := (an_group w).reversible.onto d a
  have rb := az_diff_axis w (ad_axis w du) ra db
  refine ⟨b,d,rb,an_swap w db,ud,?_⟩
  intro h g hg ug
  have gd : g=d := pin (rw_exact pin (ad_axis w du)) ((am_cancel w nu ug ud).mpr am_refl)
  subst g
  exact ⟨pin (rw_exact pin rb) ((an_group w).cancel (an_swap w hg) db am_refl),rfl⟩

/-- Testing a scalar against the unit quarter-turn detects precisely
    its skew-adjoint part being the entire scalar. -/
theorem transpose_skew (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (rl : Aligned Q e l) :
    SymmetricRead Q K L l i ↔ ∃ s, am_star Q e o l s ∧ IntrinsicSum Q l s o := by
  have ri := turn_axis w hi
  obtain ⟨j,rj,ij,_⟩ := am_star_total w ri
  obtain ⟨neg,inv⟩ := turn_star w hi ij
  have ni := fun h => am_one_live w ((am_zero w inv).mpr (.inl h))
  have nj := fun h => am_one_live w ((am_zero w inv).mpr (.inr h))
  obtain ⟨r,ri'⟩ := ap_divide w ri rl ni
  have ir := aq_comm w ri' ri
  have rr := ad_axis w ri'
  obtain ⟨v,jr,_⟩ := am_total w rj r
  have lv := ad_right w (an_group w) neg ir jr am_zero_left
  apply (transpose_ratio w k' l' ni rr ir).trans
  constructor
  · exact fun self => ⟨v,ac_star_product w ij self ir jr,lv⟩
  rintro ⟨s,ls,ll⟩
  obtain ⟨b,_,sb,_⟩ := am_star_total w rr
  have js := mul_star w ir ij sb ls
  exact am_star_move w sb am_refl ((am_cancel w nj js jr).mpr
    ((an_group w).cancel ll lv am_refl))

#print axioms deletion_change
#print axioms deletion_data
#print axioms transpose_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
