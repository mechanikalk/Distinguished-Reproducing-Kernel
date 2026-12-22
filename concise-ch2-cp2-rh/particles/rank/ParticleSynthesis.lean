import ParticleBlendRay

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {e o f h i j l n r t x z : X}
variable {A' B' C' D' F' : X → X → Prop}

/-- One fixed set of coefficients gives an observed section value
    for every tuple of frame terms. -/
def PlaneFit (Q : X → X → Prop) (e o : X) (F' : X → X → Prop)
    (R : X → X → X → X → X → Prop) (i j n l : X) : Prop :=
  ∀ x a b c d, R x a b c d → ∃ z, F' x z ∧ Blend Q e o a b c d i j n l z

/-- The compact columns take scalar values. All operations generating
    their span preserve this fact, so each value can act as a multiplier. -/
theorem particle_section_aligned (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sec : SectionSpan Q e o (fun _ => True) K F') (hit : F' x z) :
    Aligned Q e z := by
  refine sec (fun H => ∀ y, H x y → Aligned Q e y) ?_ ?_ ?_ ?_ z hit
  · intro y _ v hv
    obtain ⟨_,_,_,aa,ab⟩ := (hs_compact w).mp ((kc x y v).mp hv.2)
    exact am_closed w ab (am_closed w aa (ad_axis w aa))
  · rintro _ _ _ ih _ ⟨a,ha,sa⟩
    exact am_closed w sa (ih a ha)
  · rintro _ _ left right _ ⟨a,b,ha,hb,sum⟩
    exact an_sum_axis w (left a ha) (right b hb) sum
  exact fun _ _ ih eq y hy => ih y ((eq x y).mpr hy)

/-- Form the two parity sums within the compact span. When all four
    entries transform with one power, the combined section transforms
    with that power too, even if some entries or coefficients vanish. -/
theorem particle_synthesis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (R : X → X → X → X → X → Prop) (cj : rc_count Q e o h)
    (hit : ∀ x, ∃ a b c d, R x a b c d)
    (move : ∀ s x y a b c d u, am_mul Q e o s x y → R x a b c d → rpow_at Q e o s h u →
      ∃ A B C D, R y A B C D ∧ am_mul Q e o u a A ∧ am_mul Q e o u b B ∧
        am_mul Q e o u c C ∧ am_mul Q e o u d D)
    (sec1 : SectionSpan Q e o (fun _ => True) K A')
    (sec2 : SectionSpan Q e o (fun _ => True) K B')
    (sec3 : SectionSpan Q e o (fun _ => True) K C')
    (sec4 : SectionSpan Q e o (fun _ => True) K D')
    (take : ∀ x a b c d, R x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rn : Aligned Q e n) (rl : Aligned Q e l) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionPower Q e o F' h ∧
      PlaneFit Q e o F' R i j n l := by
  let F := SectionAdd Q
    (SectionAdd Q (SectionScale Q e o i A') (SectionScale Q e o n C'))
    (SectionAdd Q (SectionScale Q e o j B') (SectionScale Q e o l D'))
  have sec : SectionSpan Q e o (fun _ => True) K F := by
    intro S col scale add eq
    exact add _ _
      (add _ _ (scale i A' ri (sec1 S col scale add eq)) (scale n C' rn (sec3 S col scale add eq)))
      (add _ _ (scale j B' rj (sec2 S col scale add eq)) (scale l D' rl (sec4 S col scale add eq)))
  have fit : PlaneFit Q e o F R i j n l := by
    intro x a b c d terms
    obtain ⟨ax,bx,cx,dx⟩ := take x a b c d terms
    obtain ⟨p,ia,_⟩ := am_total w ri a
    obtain ⟨q,jb,_⟩ := am_total w rj b
    obtain ⟨u,nc,_⟩ := am_total w rn c
    obtain ⟨v,ld,_⟩ := am_total w rl d
    have add := (an_group w).reversible.toProbeSum.total
    obtain ⟨g,pu⟩ := add p u
    obtain ⟨k,qv⟩ := add q v
    obtain ⟨z,gk⟩ := add g k
    exact ⟨z,⟨g,k,⟨p,u,⟨a,ax,ia⟩,⟨c,cx,nc⟩,pu⟩,⟨q,v,⟨b,bx,jb⟩,⟨d,dx,ld⟩,qv⟩,gk⟩,
      particle_blend_swap w (particle_section_aligned w kc sec1 ax) (particle_section_aligned w kc sec2 bx)
        (particle_section_aligned w kc sec3 cx) (particle_section_aligned w kc sec4 dx)
        ⟨p,q,u,v,g,k,ia,jb,nc,ld,pu,qv,gk⟩⟩
  refine ⟨F,sec,?_,fit⟩
  intro s x y z sx fz
  obtain ⟨u,ru,pow,_⟩ := rpow_total w (ad_axis w sx) cj
  obtain ⟨a,b,c,d,terms⟩ := hit x
  obtain ⟨A,B,C,D,next,ua,ub,uc,ud⟩ := move s x y a b c d u sx terms pow
  obtain ⟨ay,by',cy,dy⟩ := take y A B C D next
  obtain ⟨v,fv,p,q,m,o',g,k,ai,bj,cn,dl,pm,qo,gk⟩ := fit x a b c d terms
  have vz := particle_section_single w kc two three sec fv fz
  have mul := am_total w ru
  obtain ⟨_,up,_⟩ := mul p
  obtain ⟨_,uq,_⟩ := mul q
  obtain ⟨_,um,_⟩ := mul m
  obtain ⟨_,uo,_⟩ := mul o'
  obtain ⟨_,ug,_⟩ := mul g
  obtain ⟨_,uk,_⟩ := mul k
  obtain ⟨_,uv,_⟩ := mul v
  exact ⟨u,_,pow,am_move w uv am_refl vz am_refl,_,_,
    ⟨_,_,⟨A,ay,raq_cross w ua (aq_comm w ai ri) up⟩,
      ⟨C,cy,raq_cross w uc (aq_comm w cn rn) um⟩,ag_distrib w pm up um ug⟩,
    ⟨_,_,⟨B,by',raq_cross w ub (aq_comm w bj rj) uq⟩,
      ⟨D,dy,raq_cross w ud (aq_comm w dl rl) uo⟩,ag_distrib w qo uq uo uk⟩,
    ag_distrib w gk ug uk uv⟩

#print axioms PlaneFit
#print axioms particle_section_aligned
#print axioms particle_synthesis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
