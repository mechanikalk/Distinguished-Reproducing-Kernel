import ThermalPairShells
import ThermalPairInterpolate
import ThermalPairInputs

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

theorem thermal_pair_map (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    {U' V' : X → Prop} (sub : ∀ z, U' z → V' z) :
    ∀ z, PairedOutputs Q e o K L U' z → PairedOutputs Q e o K L V' z := by
  have send : ∀ z, MatchedRows Q e o K L U' z → MatchedRows Q e o K L V' z := by
    rintro z ⟨ball,x,i,ux,xi,zi⟩
    exact ⟨ball,x,i,sub x ux,xi,zi⟩
  rintro z (⟨x,y,ux,uy,hit⟩|⟨x,y,ux,uy,hit⟩)
  · exact .inl ⟨x,y,sub x ux,sub y uy,hit⟩
  exact .inr ⟨x,y,send x ux,send y uy,hit⟩

/-- Every nonempty input produces all unit names. -/
theorem thermal_pair_unit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ux : U' x) : ∀ z, SameRow Q e z → PairedOutputs Q e o K L U' z := by
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨u,m,_,uu,_,_,_,sphere⟩ := thermal_pair_sphere w kc lp ux xx
  have orth : ∃ v, ap_value Q e o v v m ∧ ap_value Q e o u v o := by
    rcases ro_cases w m with zero|live
    · exact ⟨u,uu,ap_compat w uu am_refl am_refl zero⟩
    obtain ⟨v,⟨_,_,vv,uv⟩,_⟩ := frame_complete w uu live
    exact ⟨v,vv,uv⟩
  obtain ⟨v,vv,uv⟩ := orth
  intro z ez
  exact .inr ⟨u,v,sphere u uu,sphere v vv,
    (lp _ _ _).mpr ((ac_move w am_refl am_refl ez).2 (ac_unit w uv).2)⟩

/-- The two partner outputs in the second image share one input.
    They print the blank in the third image on the compact side. -/
theorem thermal_pair_blank (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (unit : U' e) :
    let F := PairedOutputs Q e o K L
    (∃ u v t x y, MatchedRows Q e o K L (F U') u ∧ MatchedRows Q e o K L (F U') v ∧
      MatchedRows Q e o K L (F U') t ∧ L u v x ∧ L u t y ∧ K x y o) ∧
    ∀ z, SameRow Q o z → F (F (F U')) z := by
  intro F
  obtain ⟨d,ed,_⟩ := (compact_entries w kc).2.2 e
  have start : F U' e := thermal_pair_unit w kc lp unit e am_refl
  have diag : F U' d := .inl ⟨e,e,unit,unit,ed⟩
  obtain ⟨p,q,a,b,x,y,rp,rq,pp,qq,⟨_,aa,ii⟩,⟨_,bb,jb⟩,first,second,xy⟩ :=
    thermal_pair_inputs w kc lp
  obtain ⟨na,nb,u,_,_,_,uu,mu,hm,ap,bp,sphere⟩ :=
    thermal_pair_shells w kc lp start diag ed (ro_diag w pp) aa ii bb jb
  obtain ⟨v,vv,uv⟩ := thermal_pair_interpolate w ee uu pp na rp ap hm
  obtain ⟨t,tt,ut⟩ := thermal_pair_interpolate w ee uu qq nb rq bp hm
  have vx := first u v uv
  have ty := second u t ut
  refine ⟨⟨u,v,t,x,y,mu,sphere v vv,sphere t tt,vx,ty,xy⟩,?_⟩
  intro z oz
  exact .inl ⟨x,y,.inr ⟨u,v,mu,sphere v vv,vx⟩,.inr ⟨u,t,mu,sphere t tt,ty⟩,
    (kc _ _ _).mpr ((ac_move w am_refl am_refl oz).1 ((kc _ _ _).mp xy))⟩

#print axioms thermal_pair_map
#print axioms thermal_pair_unit
#print axioms thermal_pair_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
