import RHShearCycle
import RHBareLevel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- The perpendicular column change has unit scale. Compute it
    directly from silence, before any determinant or power law. -/
theorem shear_factor (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (base : hs_pair Q e o true e e e f d) : Contact.Row Q d e := by
  have zero := ra_origin w
  have ef : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (w.1 _ _ h)).elim,
      fun h => (zero t h).elim⟩
  have move : am_mul Q e o d e e := (bare_shift w loop base).mp
    ⟨o,shear_miss w.1 zero ef e,((an_group w).reversible.toProbeSum.zero zero e).2⟩
  exact am_congr w (am_one_right w (hs_axis w base)) move am_refl am_refl

/-- Under this change every oriented area stays fixed. This uses
    only the linear tilt and multiplication by the identity. -/
theorem shear_invariant (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (ui : ContactColumn Q e f u i) (vj : ContactColumn Q e f v j) (k l : X) :
    ∃ r, Aligned Q e r ∧
      (∀ p z, ContactMinor Q u v k l p z ↔ am_mul Q e o r p z) ∧
      (∀ p z, ContactMinor Q i j k l p z ↔ am_mul Q e o r p z) := by
  obtain ⟨d,g,base,ug,gi⟩ := (bare_column w loop).mp ui
  obtain ⟨c,h,other,vh,hj⟩ := (bare_column w loop).mp vj
  have de := shear_factor w loop rot fe base
  have ce := shear_factor w loop rot fe other
  obtain ⟨m,uv⟩ := wa_total w u v
  have fixed : am_mul Q e o d m m := am_move w am_one_left (am_rev de) am_refl am_refl
  have gh := tilt_area w base uv ug vh fixed
  have ih := wa_scale w gh gi fixed
  have ij := area_scale_right w ih hj (am_move w am_one_left (am_rev ce) am_refl am_refl)
  obtain ⟨n,rn,test⟩ := bare_probes w loop k l
  obtain ⟨r,mn,_⟩ := am_total w (wa_aligned w uv) n
  exact ⟨r,am_closed w mn rn,test u v m r uv mn,test i j m r ij mn⟩

/-- One nonzero test gives equality of the two inputs. Equality
    then passes all tests, including those with vanishing minors. -/
theorem shear_comparison (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t := by
  intro z
  refine ⟨?_,bare_sample w loop⟩
  rintro ⟨u,v,k,l,i,j,r,s,ui,vj,rs,⟨b,sb⟩,t,zt,et⟩
  obtain ⟨c,_,left,right⟩ := shear_invariant w loop rot fe ui vj k l
  have nc : ¬ SameRow Q c o :=
    fun co => (am_is_zero w).mpr ((am_zero w ((left r s).mp rs)).mpr (.inl co)) b sb
  have ze := (am_cancel w nc ((left z t).mp zt) ((right e t).mp et)).mpr am_refl
  intro x y p q g h xg yh
  obtain ⟨d,rd,before,after⟩ := shear_invariant w loop rot fe xg yh p q
  obtain ⟨a,da,_⟩ := am_total w rd z
  exact ⟨a,(before z a).mpr da,(after e a).mpr (am_move w da am_refl ze am_refl)⟩

/-- This direction bypasses the existence and selection of the
    kernel. Entrywise return and the comparison come from the frame. -/
theorem shear_supply (w : rw_marked Q e o a M D P) (loop : Q e e) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t := by
  obtain ⟨f,R,N,⟨_,zero,_,rot,fe,slide,oe,_⟩,closed⟩ := hs_frame_supply w
  have run := (repeat_iff w.1 loop rot fe zero slide oe).mpr closed
  refine ⟨self_return_iff.mpr ⟨w.1,loop,(raw_whole w.1 loop).mpr ⟨run,?_⟩⟩,
    R,f,rot,fe,shear_comparison w loop rot fe⟩
  intro x y
  obtain ⟨b,v,_⟩ := ap_total w y x
  exact ⟨b,raw_path loop run w v⟩

#print axioms shear_factor
#print axioms shear_invariant
#print axioms shear_comparison
#print axioms shear_supply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
