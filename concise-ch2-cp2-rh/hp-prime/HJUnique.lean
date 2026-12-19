import HJStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {A B C E G H I J N U V W Y Z : X}


/-- Same incoming rows and the same two scalar readings give the same outputs. -/
theorem hj_step_unique (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z n u h v g) (two : NormStep Q e o z n U H V G)
    (uu : SameRow Q u U) (hh : SameRow Q h H) : SameRow Q v V ∧ SameRow Q g G := by
  obtain ⟨_,_,zu,hj,nu,y⟩ := one
  obtain ⟨_,_,zU,HJ,nU,Y⟩ := two
  have gg := (an_group w).single ((ag_rows w hh (am_congr w zu zU am_refl uu) am_refl).mp hj) HJ
  exact ⟨(an_group w).single ((ag_rows w (am_congr w nu nU am_refl uu) gg am_refl).mp y) Y,gg⟩

/-- Walks may end at distinct associates, with arbitrary frames and
    prime representatives. At a fixed prime power all four rows agree. -/
theorem hj_unique (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (pow : rpow_at Q e o p a x) :
    ∀ b c u h v g U H V G, Associate Q e o i x b → Associate Q e o i x c →
      ProbeWalk Q e o K L i d b u h v g → ProbeWalk Q e o K L i d c U H V G →
      SameRow Q u U ∧ SameRow Q h H ∧ SameRow Q v V ∧ SameRow Q g G := by
  refine rpow_induct pow (fun _ x => ∀ b c u h v g U H V G,
    Associate Q e o i x b → Associate Q e o i x c →
    ProbeWalk Q e o K L i d b u h v g → ProbeWalk Q e o K L i d c U H V G →
    SameRow Q u U ∧ SameRow Q h H ∧ SameRow Q v V ∧ SameRow Q g G) ?_ ?_
  · intro _ x _ xe b c u h v g U H V G xb xc first second
    have ex := (associate_unit w).mpr (unit_move w (unit_one w hi) (am_rev xe))
    have ub := (associate_unit w).mp (associate_trans w hi ex xb)
    have uc := (associate_unit w).mp (associate_trans w hi ex xc)
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := hj_start w hi first ub
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := hj_start w hi second uc
    exact ⟨am_refl,am_refl,am_refl,am_refl⟩
  intro a j x y ax ih inc px b c u h v g U H V G yb yc first second
  obtain ⟨b',u',h',v',g',xb,path,s,t⟩ := hj_strip w k' l' hi hp pn dd ax inc px yb first
  obtain ⟨c',U',H',V',G',xc,other,S,T⟩ := hj_strip w k' l' hi hp pn dd ax inc px yc second
  obtain ⟨uu,hh,vv,gg⟩ := ih b' c' u' h' v' g' U' H' V' G' xb xc path other
  have one := hj_step_unique w s S uu hh
  exact ⟨one.1,one.2,hj_step_unique w t T vv gg⟩

/-- The start of a walk has the literal name e. For exponent zero
    we can always use that name. Each successor attains its exact endpoint. -/
theorem hj_reach (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (pow : rpow_at Q e o p a x) :
    ∃ b u h v g, SameRow Q x b ∧ ProbeWalk Q e o K L i d b u h v g := by
  refine rpow_induct pow (fun _ x => ∃ b u h v g, SameRow Q x b ∧ ProbeWalk Q e o K L i d b u h v g) ?_ ?_
  · exact fun _ _ _ xe => ⟨e,e,o,o,e,xe,fun _ seed _ => seed⟩
  rintro _ _ x y _ ⟨b,u,h,v,g,xb,path⟩ _ px
  obtain ⟨U,H,V,G,step,_⟩ := hj_extend w k' l' hi hp pn dd path (am_move w px am_refl xb am_refl)
  exact ⟨y,U,H,V,G,am_refl,step⟩

/-- An arbitrary name of a positive power occurs as an endpoint. -/
theorem hj_trace_total (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (pow : rpow_at Q e o p a x) (na : ¬ SameRow Q a o) :
    ∃ t, ProbeTrace Q e o K L i d x t ∧
      ∀ r, ProbeTrace Q e o K L i d x r → SameRow Q r t := by
  obtain ⟨b,y,prev,_,py⟩ := (rpow_cases pow).resolve_left (fun h => na h.1)
  obtain ⟨c,_,_,_,_,yc,path⟩ := hj_reach w k' l' hi hp pn dd prev
  obtain ⟨u,h,v,g,step,_⟩ := hj_extend w k' l' hi hp pn dd path (am_move w py am_refl yc am_refl)
  obtain ⟨t,ug⟩ := (an_group w).reversible.toProbeSum.total u g
  refine ⟨t,⟨u,h,v,g,step,ug⟩,?_⟩
  rintro r ⟨U,H,V,G,other,UG⟩
  have xx := associate_self w hi x
  obtain ⟨uu,_,_,gg⟩ := hj_unique w k' l' hi hp pn dd pow x x U H V G u h v g xx xx other step
  exact (an_group w).single ((ag_rows w uu gg am_refl).mp UG) ug

#print axioms hj_step_unique
#print axioms hj_unique
#print axioms hj_reach
#print axioms hj_trace_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
