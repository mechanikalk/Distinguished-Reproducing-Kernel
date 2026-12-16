import SignedExactSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- If the proposed table has any entry at the blank pair, it also
    has the unit there. A successful comparison supplies that entry.
    The other table has only the unit there. -/
theorem hs_exact_cancel_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (axis : ∀ x y z, K x y z → Aligned Q e z)
    (unit : ∀ t, K o o t → K o o e) (read : L o o e) (only : ∀ t, L o o t → t = e) :
    (∀ x y z, hs_rescale Q e o c K x y z ↔ L x y z) ↔
      c = e ∧ ∀ x y z, K x y z ↔ L x y z := by
  have stable (x y z : X) : hs_rescale Q e o e K x y z ↔ K x y z := by
    refine ⟨?_,hs_exact_retain⟩
    rintro ⟨t,kt,m⟩
    have zt : z = t := pin (rw_exact pin (axis x y t kt))
      (am_congr w m am_one_left am_refl am_refl)
    subst z
    exact kt
  constructor
  · intro same
    obtain ⟨t,kt,m⟩ := (same o o e).mpr read
    have ce := only c ((same o o c).mp ⟨e,unit t kt,hs_exact_factor m⟩)
    subst c
    exact ⟨rfl,fun x y z => (stable x y z).symm.trans (same x y z)⟩
  rintro ⟨ce,same⟩
  subst c
  exact fun x y z => (stable x y z).trans (same x y z)

/-- Neither candidate exponent needs to be supplied as a count.
    The power witnesses at the blank pair give that information. -/
theorem hs_exact_normalize (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (u v i j : X) :
    Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
    u = e ∧ v = e ∧ Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) := by
  have blank := ap_zero w o
  have one := ac_unit w blank
  have axisK : ∀ x y z, rgc_eval Q e o i x y z → Aligned Q e z := by
    rintro x y z ⟨_,_,_,_,p⟩
    exact rpow_axis w p
  have axisL : ∀ x y z, rgc_partner Q e o j x y z → Aligned Q e z := by
    rintro x y z ⟨_,_,_,_,_,_,_,_,g⟩
    rcases g with ⟨_,h⟩|m
    · exact am_along (am_null w) (am_rev h)
    exact ad_axis w (am_reverse w m)
  have unitK : ∀ t, rgc_eval Q e o i o o t → rgc_eval Q e o i o o e := by
    rintro t ⟨_,_,_,_,p⟩
    exact (rgc_unit w (rpow_count p) blank).1
  have unitL : ∀ t, rgc_partner Q e o j o o t → rgc_partner Q e o j o o e := by
    rintro t ⟨_,_,_,_,_,_,_,p,_⟩
    exact (rgc_unit w (rpow_count p) blank).2
  have left := hs_exact_cancel_scale (c := u) w pin axisK unitK one.1
    (fun _ h => pin (.inl rfl) (ac_compact_unique w h one.1))
  have right := hs_exact_cancel_scale (c := v) w pin axisL unitL one.2
    (fun _ h => pin (.inl rfl) (ac_partner_unique w h one.2))
  refine ((rax_literal w).trans (rax_formula w)).trans ?_
  constructor
  · rintro ⟨k,l⟩
    obtain ⟨ue,a⟩ := left.mp k
    obtain ⟨ve,b⟩ := right.mp l
    exact ⟨ue,ve,((rax_literal w).trans (rax_formula w)).mpr ⟨a,b⟩⟩
  rintro ⟨ue,ve,h⟩
  obtain ⟨a,b⟩ := ((rax_literal w).trans (rax_formula w)).mp h
  exact ⟨left.mpr ⟨ue,a⟩,right.mpr ⟨ve,b⟩⟩

/-- Two independent scales and two independent exponent names.
    The same contact test determines all four. -/
theorem hs_exact_four_parameters (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c) (u v i j : X) :
    Concise.ContactInput.observe Q e
      (hs_rescale Q e o u (rgc_eval Q e o i)) (hs_rescale Q e o v (rgc_partner Q e o j)) ↔
    u = e ∧ v = e ∧ i = c ∧ j = c := by
  have rc := rw_exact pin (an_sum_axis w (an_sum_axis w am_unit am_unit ee) am_unit be)
  have eq (x : X) : rd_terminal Q e o x ↔ x = c := by
    refine (rd_terminal_iff w ee be).trans ⟨fun h => pin rc h,?_⟩
    rintro rfl
    exact am_refl
  refine (hs_exact_normalize w pin u v i j).trans ?_
  constructor
  · rintro ⟨a,d,h⟩
    obtain ⟨p,q⟩ := ((rax_literal w).trans (rax_degree w)).mp h
    exact ⟨a,d,(eq i).mp p,(eq j).mp q⟩
  rintro ⟨a,d,p,q⟩
  exact ⟨a,d,((rax_literal w).trans (rax_degree w)).mpr ⟨(eq i).mpr p,(eq j).mpr q⟩⟩

/-- The axis condition turns the relational inverse into a
    unique point. Zero has neither a left nor a right inverse. -/
theorem hs_exact_axis_inverse (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (a : X) :
    (Aligned Q e a ∧ ¬ a = o) ↔
      ∃ b, Aligned Q e b ∧ (¬ b = o) ∧
        (∀ t, am_mul Q e o a t e ↔ t = b) ∧ (∀ t, am_mul Q e o t a e ↔ t = b) := by
  have ro := rw_exact pin (am_null w)
  constructor
  · rintro ⟨ax,na⟩
    obtain ⟨b,ab,nb,_,p,q,left,right⟩ := am_inverse w ax (fun h => na (pin ro h))
    have rb := rw_exact pin ab
    refine ⟨b,ab,?_,fun t => ⟨fun h => pin rb (left t h),?_⟩,
      fun t => ⟨fun h => pin rb (right t h),?_⟩⟩
    · rintro rfl
      exact nb am_refl
    · rintro rfl
      exact p
    rintro rfl
    exact q
  rintro ⟨b,_,_,left,_⟩
  have m := (left b).mpr rfl
  refine ⟨ad_axis w m,?_⟩
  rintro rfl
  exact am_one_live w ((am_zero w m).mpr (.inl am_refl))

/-- The sum and product graphs, including off-axis inputs, return
    on either decoded face. Keep the original mark and blank. -/
theorem hs_exact_frame_return (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (side : Equivalent R (Links K) ∨ Equivalent R (Links L)) :
    (∃ N, rw_marked R e o f N D P) ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ x y z, am_mul Q e o x y z ↔ am_mul R e o x y z) := by
  have alt : Equivalent Q R ∨ Equivalent (po_flip Q o) R := by
    rcases au_pair w k l with ⟨p,q⟩|⟨p,q⟩
    · rcases side with a|b
      · exact .inl (fun x y => (p x y).trans (a x y).symm)
      exact .inr (fun x y => (q x y).trans (b x y).symm)
    rcases side with a|b
    · exact .inr (fun x y => (q x y).trans (a x y).symm)
    exact .inl (fun x y => (p x y).trans (b x y).symm)
  rcases alt with d|d
  · exact ⟨⟨M,au_marked d w⟩,d.sum,fun _ _ _ => ⟨au_mul d,au_mul d.reverse⟩⟩
  have m := hs_flip_marked w
  refine ⟨⟨_,au_marked d m⟩,fun x y z =>
    ((an_flip w).2.2.1 x y z).symm.trans (d.sum x y z),?_⟩
  intro x y z
  exact ⟨fun h => au_mul d (hs_flip_product w h),
    fun h => au_mul (an_flip w).2.1 (hs_flip_product m (au_mul d.reverse h))⟩

/-- Begin with just the named datum. One set of witnesses works
    when the geometry is read again from either selected table. -/
theorem hs_exact_joint_selection (h : Concise.ContactInput.datum Q) :
    ∃ e o b c K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧
      Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
      (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
      ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        Concise.ContactInput.datum R ∧ Origin R o ∧
        (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
        (∀ x y z, am_mul Q e o x y z ↔ am_mul R e o x y z) ∧
        (∀ a, (Aligned R e a ∧ ¬ a = o) ↔
          ∃ d, Aligned R e d ∧ (¬ d = o) ∧
            (∀ t, am_mul R e o a t e ↔ t = d) ∧ (∀ t, am_mul R e o t a e ↔ t = d)) ∧
        (∀ u v i j, Concise.ContactInput.observe R e
          (hs_rescale R e o u (rgc_eval R e o i)) (hs_rescale R e o v (rgc_partner R e o j)) ↔
          u = e ∧ v = e ∧ i = c ∧ j = c) ∧
        (∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
        ∀ Z, Z ↔ ∀ T, pure_chain K L Z T → T := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  refine ⟨e,o,b,c,K,L,s,pin,ra_origin w,ee,be,k,l,?_⟩
  intro R side
  obtain ⟨sr,pr,hr⟩ := hs_exact_decode s pin R side
  obtain ⟨⟨_,r⟩,add,mul⟩ := hs_exact_frame_return w k l side
  exact ⟨hr,ra_origin r,add,mul,hs_exact_axis_inverse r pr,
    hs_exact_four_parameters r pr ((add e e b).mp ee) ((add b e c).mp be),
    hs_exact_repeat s R side,fun Z => ⟨fun z => rax_register Z z X R e K L sr,
      fun back => back Z (pure_chain_start K L Z)⟩⟩

/-- An inhabited example where all four choices are forced.
    No choice of field, exponent, scale, or model is a parameter. -/
theorem hs_exact_joint_model :
    ∃ (Y : Type) (Q : Y → Y → Prop) (e o b c : Y) (K L : Y → Y → Y → Prop),
      Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧
      Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        Concise.ContactInput.datum R ∧
        ∀ u v i j, Concise.ContactInput.observe R e
          (hs_rescale R e o u (rgc_eval R e o i)) (hs_rescale R e o v (rgc_partner R e o j)) ↔
          u = e ∧ v = e ∧ i = c ∧ j = c := by
  obtain ⟨Y,Q,h⟩ := sgl_exists
  obtain ⟨e,o,b,c,K,L,s,_,z,ee,be,_,_,back⟩ := hs_exact_joint_selection h
  refine ⟨Y,Q,e,o,b,c,K,L,h,s,z,ee,be,?_⟩
  intro R side
  obtain ⟨hr,_,_,_,_,joint,_⟩ := back R side
  exact ⟨hr,joint⟩

#print axioms hs_exact_cancel_scale
#print axioms hs_exact_normalize
#print axioms hs_exact_four_parameters
#print axioms hs_exact_axis_inverse
#print axioms hs_exact_frame_return
#print axioms hs_exact_joint_selection
#print axioms hs_exact_joint_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
