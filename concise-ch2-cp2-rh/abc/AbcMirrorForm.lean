import AbcTriLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b u v A B U V : X}

/-- The unsigned square gap and double product give the two legs.
    For two odd inputs, both readings are halved. -/
def AbcMirrorForm (Q : X → X → Prop) (e o a b u v : X) : Prop :=
  ∃ d t x y, IntrinsicSum Q e e d ∧ am_mul Q e o a b t ∧
    am_mul Q e o a a x ∧ am_mul Q e o b b y ∧
    (((CountDvd Q e o d a ∨ CountDvd Q e o d b) ∧ am_mul Q e o d t v ∧
      (IntrinsicSum Q x u y ∨ IntrinsicSum Q y u x)) ∨
    ((¬ CountDvd Q e o d a) ∧ (¬ CountDvd Q e o d b) ∧ SameRow Q t v ∧
      ∃ w, IntrinsicSum Q u u w ∧ (IntrinsicSum Q x w y ∨ IntrinsicSum Q y w x)))

theorem abc_mirror_form_swap (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (form : AbcMirrorForm Q e o a b u v) :
    AbcMirrorForm Q e o b a u v := by
  obtain ⟨d,t,x,y,two,ab,aa,bb,legs⟩ := form
  refine ⟨d,t,y,x,two,aq_comm w ab (cd_axis w hb),bb,aa,?_⟩
  rcases legs with ⟨even,dv,gap⟩|⟨oa,ob,tv,h,uu,gap⟩
  · exact .inl ⟨even.elim (fun da => .inr da) (fun db => .inl db),dv,
      gap.elim (fun xu => .inr xu) (fun yu => .inl yu)⟩
  exact .inr ⟨ob,oa,tv,h,uu,gap.elim (fun xh => .inr xh) (fun yh => .inl yh)⟩

/-- When the two readings take opposite orders the two gaps sum
    to zero, so each is zero by nonnegativity. -/
theorem abc_mirror_gap_unique (w : rw_marked Q e o f M D P) {x y p q : X}
    (hu : rc_count Q e o u) (hU : rc_count Q e o U)
    (left : IntrinsicSum Q x u y ∨ IntrinsicSum Q y u x)
    (right : IntrinsicSum Q p U q ∨ IntrinsicSum Q q U p)
    (xp : SameRow Q x p) (yq : SameRow Q y q) : SameRow Q u U := by
  have g := an_group w
  have opposite {i j : X} (ij : IntrinsicSum Q i u j) (ji : IntrinsicSum Q j U i) :
      SameRow Q u U := by
    obtain ⟨z,uU⟩ := g.reversible.toProbeSum.total u U
    have zo := g.cancel (az_rotate w ij uU ji) (g.reversible.toProbeSum.zero (ra_origin w) i).2 am_refl
    have zero := ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hU)
      ((ag_rows w am_refl am_refl zo).mp uU)
    exact am_trans zero.1 (am_rev zero.2)
  rcases left with xu|yu
  · have pu := (ag_rows w xp am_refl yq).mp xu
    rcases right with pU|qU
    · exact g.cancel pu pU am_refl
    exact opposite pu qU
  have qu := (ag_rows w yq am_refl xp).mp yu
  rcases right with pU|qU
  · exact opposite qu pU
  exact g.cancel qu qU am_refl

/-- Parity is invariant under agreement of the input rows.
    In the odd case agreement of the doubled gaps cancels at two. -/
theorem abc_mirror_form_unique (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hU : rc_count Q e o U)
    (ab : AbcMirrorForm Q e o a b u v) (AB : AbcMirrorForm Q e o A B U V)
    (aA : SameRow Q a A) (bB : SameRow Q b B) : SameRow Q u U ∧ SameRow Q v V := by
  obtain ⟨d,t,x,y,two,at',aa,bb,left⟩ := ab
  obtain ⟨D',T,H,J,two',AT,AA,BB,right⟩ := AB
  have dD := (an_group w).single two two'
  have tT := am_congr w at' AT aA bB
  have xH := am_congr w aa AA aA aA
  have yJ := am_congr w bb BB bB bB
  rcases left with ⟨even,dv,gap⟩|⟨oa,ob,tv,h,uu,gap⟩
  · rcases right with ⟨_,DV,gap'⟩|⟨oA,oB,_⟩
    · exact ⟨abc_mirror_gap_unique w hu hU gap gap' xH yJ,am_congr w dv DV dD tT⟩
    exact (even.elim (fun da => oA (cd_move w da dD aA))
      (fun db => oB (cd_move w db dD bB))).elim
  rcases right with ⟨even,_⟩|⟨_,_,TV,l,UU,gap'⟩
  · exact (even.elim (fun DA => oa (cd_move w DA (am_rev dD) (am_rev aA)))
      (fun DB => ob (cd_move w DB (am_rev dD) (am_rev bB)))).elim
  have hl := abc_mirror_gap_unique w (count_add w hu hu uu) (count_add w hU hU UU)
    gap gap' xH yJ
  have du := (ri_double w two).mpr uu
  have dU := (ri_double w two).mpr UU
  exact ⟨(am_cancel w (abc_leg_two_prime w two).2.1 du dU).mpr hl,
    am_trans (am_rev tv) (am_trans tT TV)⟩

#print axioms AbcMirrorForm
#print axioms abc_mirror_form_swap
#print axioms abc_mirror_gap_unique
#print axioms abc_mirror_form_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
