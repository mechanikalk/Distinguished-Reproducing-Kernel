import RHBareColumn
import RHLineBasis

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


/-- The difference of two composite actions is the action of the
    difference. There is no invertibility hypothesis on either. -/
theorem bare_minor (w : rw_marked Q e o f M D P) (loop : Q e e)
    (uk : ap_value Q e o u k a) (ul : ap_value Q e o u l b)
    (vk : ap_value Q e o v k c) (vl : ap_value Q e o v l d) (minor : hp_minor Q e o a b c d n) :
    ContactMinor Q u v k l p z ↔ am_mul Q e o n p z := by
  have rn := hp_minor_axis w vk.1 vl.1 minor
  obtain ⟨i,j,ad,bc,sum⟩ := minor
  constructor
  · rintro ⟨r,s,t,h,pr,rs,pt,th,add⟩
    have h₁ := am_compose w ad ((bare_product w loop vl).mp pr) ((bare_product w loop uk).mp rs)
    have h₂ := am_compose w bc ((bare_product w loop vk).mp pt) ((bare_product w loop ul).mp th)
    obtain ⟨m,nm,_⟩ := am_total w rn p
    have mz := (an_group w).cancel (ad_right w (an_group w) sum h₂ nm h₁) add am_refl
    exact am_move w nm am_refl am_refl mz
  intro nz
  obtain ⟨r,dr,_⟩ := am_total w vl.1 p
  obtain ⟨t,ct,_⟩ := am_total w vk.1 p
  obtain ⟨s,as',_⟩ := am_total w uk.1 r
  obtain ⟨h,bh,_⟩ := am_total w ul.1 t
  exact ⟨r,s,t,h,(bare_product w loop vl).mpr dr,(bare_product w loop uk).mpr as',
    (bare_product w loop vk).mpr ct,(bare_product w loop ul).mpr bh,
    ad_right w (an_group w) sum (am_compose w bc ct bh) nz (am_compose w ad dr as')⟩

/-- Pairing with an arbitrary point is a linear combination of
    the two coordinate readings. -/
theorem bare_combine (w : rw_marked Q e o f M D P)
    (ek : ap_value Q e o e k s) (fk : ap_value Q e o f k t)
    (xe : ap_value Q e o x e a) (xf : ap_value Q e o x f b)
    (xk : ap_value Q e o x k i) : hp_combine Q e o a b s t i := by
  obtain ⟨l,m,u,rl,_,mf,lu⟩ := av_coordinates w x
  obtain ⟨xl,xm⟩ := ap_coordinates w lu mf rl
  obtain ⟨p,ls,_⟩ := am_total w rl s
  obtain ⟨q,mt,_⟩ := am_total w (ad_axis w mf) t
  obtain ⟨r,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have xr := ap_add w (ap_linear w ek (am_one_right w rl) ls) (ap_linear w fk mf mt) lu pq
  exact ⟨p,q,am_move w ls (ap_unique w xl xe) am_refl am_refl,
    am_move w mt (ap_unique w xm xf) am_refl am_refl,
    (ag_rows w am_refl am_refl (ap_unique w xr xk)).mp pq⟩

#print axioms bare_minor
#print axioms bare_combine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
