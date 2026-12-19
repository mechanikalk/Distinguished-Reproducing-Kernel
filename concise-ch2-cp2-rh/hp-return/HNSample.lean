import HNObserve
import HNReverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y : X}
variable {α : Type} {I : α → Prop} {ι j : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A C : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N U V : (X × (α → X)) × (X × (α → X))}
variable {Δ : ((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop}

/-- Choose two consecutive actions using the actual discrepancy table
    of the input and the reverse table for that very discrepancy. -/
theorem hn_sample (w : rw_marked Q e o f M D P) (ready : HKReady Q e o I F ι A)
    (dual : HNDual Q e o ι F A C) (seen : HOSpace Q e o F (A o o) U) :
    ∃ B₀ C₀ t k φ ρ χ, HOAction Q e o F (A o o) U B₀ ∧ HOAction Q e o F (A o o) B₀ C₀ ∧
      A o o φ ρ ∧ C t k ρ χ ∧
      (∀ j, I j → am_mul Q e o U.1.1 (U.1.2 j) (φ j)) ∧
      (∀ j, I j → am_mul Q e o B₀.2.1 (B₀.2.2 j) (ρ j)) ∧
      (∀ j, I j → am_mul Q e o C₀.1.1 (C₀.1.2 j) (χ j)) := by
  have total := hk_total w ready
  obtain ⟨idx,_,head,fill,spike,_⟩ := ready
  obtain ⟨φ,ρ,mem,all,forth⟩ := hk_supply (Z:=U.1) w idx fill seen.1.1
    (hk_start w idx head spike seen.1)
  obtain ⟨t,k,χ,blank,rev,back⟩ := hn_reverse w dual ρ
  obtain ⟨Y,uy⟩ := total U seen
  let B₀ := (Y.1,(e,ρ))
  have ub : HOAction Q e o F (A o o) U B₀ :=
    ⟨seen,⟨uy.2.1.1,(ho_ends w idx forth).2⟩,forth,uy.2.2.2⟩
  obtain ⟨Z,bz⟩ := total B₀ ub.2.1
  refine ⟨B₀,((e,χ),Z.2),t,k,φ,ρ,χ,ub,?_,mem,rev,all,
    fun _ _ => am_one_left,fun _ _ => am_one_left⟩
  exact ⟨ub.2.1,⟨(hk_input (Z:=(e,χ)) w idx head spike fill).mpr
    (am_move w am_one_left am_refl am_refl blank),bz.2.1.2⟩,bz.2.2.1,back⟩

theorem hn_input_has (w : rw_marked Q e o f M D P) (j : α) :
    HNHas (HNView Q e o I F R N) (HNInput Q e o j) := by
  intro Δ view
  obtain ⟨U,V,uv⟩ := view.1
  have blind := view.2.1 U V uv
  obtain ⟨x,ax,_⟩ := am_total w (ho_valid blind.1).1 (U.1.2 j)
  obtain ⟨y,by',_⟩ := am_total w (ho_valid blind.2.1).1 (V.1.2 j)
  obtain ⟨c,gap⟩ := hn_gap w x y
  exact ⟨c,U,V,x,y,uv,ax,by',gap⟩

theorem hn_output_has (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) (j : α) :
    HNHas (HNView Q e o I F R N) (HNOutput Q e o F R j) := by
  intro Δ view
  have next := hn_forward w idx total seed view
  obtain ⟨U,V,uv⟩ := next.1
  have blind := next.2.1 U V uv
  obtain ⟨x,ax,_⟩ := am_total w (ho_valid blind.1).2 (U.2.2 j)
  obtain ⟨y,by',_⟩ := am_total w (ho_valid blind.2.1).2 (V.2.2 j)
  obtain ⟨c,gap⟩ := hn_gap w x y
  exact ⟨c,U,V,x,y,uv,ax,by',gap⟩

/-- The same input difference is valid for every presentation of the view. -/
theorem hn_input_at (w : rw_marked Q e o f M D P) (view : HNView Q e o I F R N Δ)
    (uv : Δ U V) (jh : I j) (ax : am_mul Q e o U.1.1 (U.1.2 j) x)
    (by' : am_mul Q e o V.1.1 (V.1.2 j) y) :
    ∀ c, HNInput Q e o j Δ c → HNGap Q e o x y c := by
  rintro c ⟨Y,Z,a,b,yz,ya,zb,gap⟩
  obtain ⟨r,s,ar,bs,sc⟩ := gap
  obtain ⟨yu,zv⟩ := view.2.2 Y Z U V yz uv
  exact ⟨r,s,ap_compat w ar (yu.1 j jh a x ya ax) am_refl am_refl,
    ap_compat w bs (zv.1 j jh b y zb by') am_refl am_refl,sc⟩

/-- The advanced view supplies the same agreement in the response slot. -/
theorem hn_output_at (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) (view : HNView Q e o I F R N Δ)
    (uv : HNForward Q e o F R Δ U V) (jh : I j) (ax : am_mul Q e o U.2.1 (U.2.2 j) x)
    (by' : am_mul Q e o V.2.1 (V.2.2 j) y) :
    ∀ c, HNOutput Q e o F R j Δ c → HNGap Q e o x y c := by
  rintro c ⟨Y,Z,a,b,yz,ya,zb,gap⟩
  obtain ⟨r,s,ar,bs,sc⟩ := gap
  obtain ⟨yu,zv⟩ := (hn_forward w idx total seed view).2.2 Y Z U V yz uv
  exact ⟨r,s,ap_compat w ar (yu.2 j jh a x ya ax) am_refl am_refl,
    ap_compat w bs (zv.2 j jh b y zb by') am_refl am_refl,sc⟩

#print axioms hn_sample
#print axioms hn_input_has
#print axioms hn_output_has
#print axioms hn_input_at
#print axioms hn_output_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
