import RHChartStabilizer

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

theorem chart_names (w : rw_marked Q e o f M D P)
    (h : ChartPart Q e o R x y) (yz : SameRow Q y z) : ChartPart Q e o R x z := by
  obtain ⟨i,ni,U,g,s,t⟩ := h
  exact ⟨i,ni,U,g,s,am_move w t am_refl yz am_refl⟩

/-- A common unit on the two lifts cancels before taking any powers. -/
theorem phase_pair (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (unit : NormAt Q e o i e)
    (one : ChartLift Q e o R x u i) (two : ChartLift Q e o R y v i)
    (xy : ap_value Q e o x y a) : ap_value Q e o u v a := by
  obtain ⟨_,U,h,s⟩ := one
  obtain ⟨_,V,g,t⟩ := two
  obtain ⟨j,ij,norm⟩ := unit
  obtain ⟨r,uv⟩ := hs_total w sign am_unit am_unit u v
  obtain ⟨_,val,pair⟩ := gram_factor (A₁:=(e,u)) (A₃:=(e,v)) w uv s t ij norm
  obtain ⟨_,_,old,so,p⟩ := (hs_affine w).mp ((law h g _).mpr pair)
  obtain ⟨_,_,new,sn,q⟩ := (hs_affine w).mp uv
  have same := (an_group w).cancel q p (am_congr w am_one_left val am_refl am_refl)
  have eq := hs_sign_unique w (hs_reverse_sign w sn) (hs_reverse_sign w so) same
  exact ap_compat w new am_refl am_refl (am_trans eq (ap_unique w old xy))

theorem fixed_action (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R)
    (fixed : ChartPart Q e o R o o) : TableAction K (ChartPart Q e o R) := by
  obtain ⟨i,hit⟩ := fixed
  obtain ⟨unit,total,same⟩ := fixed_phase w law all hit
  have common {x u : X} (h : ChartPart Q e o R x u) : ChartLift Q e o R x u i := by
    obtain ⟨j,g⟩ := h
    have eq := same x u j g
    obtain ⟨_,U,h,p,q⟩ := g
    exact ⟨hit.1,U,h,am_move w p eq am_refl am_refl,am_move w q eq am_refl am_refl⟩
  refine hs_pair_to_action w k' l' ?_ (fun h z => chart_names w h z) ?_
  · intro x
    obtain ⟨u,h⟩ := total x
    exact ⟨u,i,h⟩
  intro x y u v a xu yv xy
  exact phase_pair w law unit (common xu) (common yv) xy

/-- For a homogeneous isometry, precisely the stabilizer acts on every
    point of the affine chart. This is stronger than preserving the ball. -/
theorem chart_action_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R) :
    (TableAction K (ChartPart Q e o R) ↔ ∀ x, ∃ y, ChartPart Q e o R x y) ∧
    (TableAction K (ChartPart Q e o R) ↔ ChartPart Q e o R o o) ∧
    (TableAction K (ChartPart Q e o R) ↔
      ∃ i, NormAt Q e o i e ∧ (∀ x, ∃ y, ChartLift Q e o R x y i) ∧
        ∀ x y j, ChartLift Q e o R x y j → SameRow Q j i) ∧
    (TableAction K (ChartPart Q e o R) ↔ TableAction L (ChartPart Q e o R)) := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have fixed : TableAction K (ChartPart Q e o R) ↔ ChartPart Q e o R o o :=
    ⟨fun a => frame_origin w k' l' a am_refl,fixed_action w k' l' law all⟩
  refine ⟨⟨fun a => a.total,fun h => fixed.mpr (full_fixes_origin w law all h)⟩,
    fixed,⟨?_,?_⟩,(hs_same_group sol _).2⟩
  · intro act
    obtain ⟨i,h⟩ := fixed.mp act
    exact ⟨i,fixed_phase w law all h⟩
  rintro ⟨i,_,t,_⟩
  apply fixed.mpr
  apply full_fixes_origin w law all
  intro x
  obtain ⟨y,h⟩ := t x
  exact ⟨y,i,h⟩

/-- This identifies the actions on the plane. The central phase of a
    homogeneous representative is invisible in the projective action. -/
theorem lift_table_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (sign : Bool) (T : X → X → Prop) :
    TableAction K T ↔ ∃ R, hs_defined Q e R ∧ hs_preserves Q e o sign R ∧
      ChartPart Q e o R o o ∧ Equivalent T (ChartPart Q e o R) := by
  constructor
  · intro act
    obtain ⟨all,_,law,test⟩ := unit_lift w k' act
    have step {x y : X} (xy : T x y) :
        ChartPart Q e o (hs_extend Q e (SameRow Q) T) x y :=
      ⟨e,am_one_live w,(e,y),(test x y).mpr xy,am_one_left,am_one_left⟩
    refine ⟨_,all,law sign,step (frame_origin w k' l' act am_refl),?_⟩
    intro x y
    refine ⟨step,?_⟩
    rintro ⟨i,_,U,⟨_,eu,xu⟩,s⟩
    have ei := am_trans eu (am_rev (lift_first w s))
    have yu := am_congr w am_one_left s.2 ei am_refl
    exact act.respects am_refl ((hs_point_rows w k' l' _ _).2.mp (am_rev yu)) xu
  rintro ⟨R,all,law,fixed,eq⟩
  have act := fixed_action w k' l' law all fixed
  constructor
  · intro x
    obtain ⟨y,h⟩ := act.total x
    exact ⟨y,(eq _ _).mpr h⟩
  · intro y
    obtain ⟨x,h⟩ := act.onto y
    exact ⟨x,(eq _ _).mpr h⟩
  · exact fun a b h => (eq _ _).mpr (act.respects a b ((eq _ _).mp h))
  exact fun a b => act.compares ((eq _ _).mp a) ((eq _ _).mp b)

#print axioms chart_names
#print axioms phase_pair
#print axioms fixed_action
#print axioms chart_action_iff
#print axioms lift_table_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
