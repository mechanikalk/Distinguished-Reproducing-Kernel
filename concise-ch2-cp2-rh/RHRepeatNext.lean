import RHRepeatTable
import RHRepeatStages
import RHRepeatMirror
import RHRepeatSupply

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
variable {H G A B U V R S N T : X → X → Prop}


theorem repeat_return (s : rax_solution Q e K L) : Contact.Return K L := by
  intro x y hx hy
  obtain ⟨p,u,v,pe,ep,k,l⟩ := repeat_cubic s x y hx hy
  obtain ⟨_,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨⟨r,h,_⟩,t,g,_⟩ := ac_total w x y
  have hr := (k' _ _ _).mpr h
  have ht := (l' _ _ _).mpr g
  exact ⟨u,v,⟨p,e,.inl ⟨pe,ep⟩⟩,⟨r,hr,.inl ((k r).mp hr)⟩,t,ht,.inl ((l t).mp ht)⟩

/-- Each comparison among prior outputs has an ordered reproduction
    using only the next stage, with the same labels in both faces. -/
theorem repeat_cover (s : rax_solution Q e K L) (loop : Q e e) (n : Nat)
    (hx : UnitStage Q e n x) (hy : UnitStage Q e n y) :
    ∃ p u v, K p e u ∧ K e p v ∧
      UnitStage Q e (Nat.succ n) u ∧ UnitStage Q e (Nat.succ n) v ∧
      hs_match K L x y u v := by
  obtain ⟨o,f,M,D,P,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨a,ha,xy⟩ := repeat_pairing w loop n hx hy
  have run := ((repeat_support loop).mp ⟨K,L,s⟩).1
  obtain ⟨H,G,u,r,eu,ua⟩ := (repeat_roots w.1 loop run a xy.1).resolve_left
    (repeat_live loop n a ha)
  have hu : UnitStage Q e (Nat.succ n) u := ⟨H,G,a,r,eu,ua,ha⟩
  obtain ⟨c,cu⟩ := repeat_stage_cube w loop _ u hu
  obtain ⟨p,v,pe,ep,uv⟩ := repeat_emit w k' cu
  have value := hs_pair_product w uv (am_of (o:=o) r eu ua)
  exact ⟨p,u,v,pe,ep,hu,repeat_adjoint w loop _ u v hu uv,pair_outputs w k' l' xy value⟩

theorem repeat_unit (n : Nat) : UnitStage Q e n e := by
  induction n with
  | zero => exact am_refl
  | succ m step => exact repeat_keep m e step

/-- Every permitted new label lies in the next stage. The converse
    realizes each first image by a compact cell with the unit. -/
theorem repeat_next (s : rax_solution Q e K L) (loop : Q e e) (n : Nat) :
    Contact.Next K L (UnitStage Q e n) u ↔ UnitStage Q e (Nat.succ n) u := by
  obtain ⟨o,f,M,D,P,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · rintro ⟨x,y,v,hx,hy,⟨p,q,rev⟩,hit⟩
    obtain ⟨a,ha,xy⟩ := repeat_pairing w loop n hx hy
    have uv := repeat_mirror w k' l' rev
    have value := repeat_resolve w loop n ha xy (hs_match_tables k' l' hit)
    obtain ⟨b,uu,_⟩ := am_total w (am_star_axis w uv) u
    have ba := ap_unique w (hs_pair_product w uv uu) value
    have sq := am_move w uu am_refl am_refl ba
    obtain ⟨H,G,r,eu,ua⟩ := sq.resolve_left
      (fun z => repeat_live loop n a ha ((am_is_zero w).mpr z.2))
    exact ⟨H,G,a,am_exact w r,eu,ua,ha⟩
  rintro ⟨H,G,a,r,eu,ua,ha⟩
  have hu : UnitStage Q e (Nat.succ n) u := ⟨H,G,a,r,eu,ua,ha⟩
  obtain ⟨c,cu⟩ := repeat_stage_cube w loop _ u hu
  obtain ⟨p,v,pe,ep,uv⟩ := repeat_emit w k' cu
  have he : UnitStage Q e n e := repeat_unit n
  have value := hs_pair_product w uv (am_of (o:=o) r eu ua)
  exact ⟨a,e,v,ha,he,⟨p,e,.inl ⟨pe,ep⟩⟩,
    pair_outputs w k' l' (ap_scalar w (repeat_stage_axis n a ha)) value⟩

#print axioms repeat_return
#print axioms repeat_cover
#print axioms repeat_unit
#print axioms repeat_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
