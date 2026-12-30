import AbcMirrorChoice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {Y U V W : X}

/-- A single input, with just one qualifying lift required for each
    selected original height, regardless of how many sums select it. -/
def AbcMirrorPass (Q : X → X → Prop) (e o k Y x : X) : Prop :=
  rc_count Q e o x ∧ ∃ y n, am_mul Q e o x x y ∧ IntrinsicSum Q y e n ∧
    AbcFullReturn Q e o n ∧ ∀ c, Within Q e o c Y → AbcEarlyHeight Q e o k c →
      ∃ K, AbcMirrorChoice Q e o k c K ∧ CountDvd Q e o K n

/-- Use the product of representatives of the occupied heights.
    Reduce the input modulo the product, retaining every required hit. -/
theorem abc_mirror_return (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (YY : am_mul Q e o Y Y U) (UU : am_mul Q e o U U W) (hV : rc_count Q e o V)
    (few : AbcAtMost Q e o V (fun c d f' => SameRow Q c d ∧ SameRow Q c f' ∧ Within Q e o c Y ∧
      ∃ j, rc_count Q e o j ∧ Within Q e o j k ∧ AbcEarlyHeight Q e o j c)) :
    ∃ x v, AbcMirrorPass Q e o k Y x ∧ rpow_at Q e o W V v ∧ Smaller Q e o x v := by
  have live : ∀ c, AbcEarlyHeight Q e o k c → ¬ SameRow Q c o := by
    rintro c ⟨a,b,_,_,_,_,_,ha,hb,na,_,sum,_⟩
    exact abc_add_live w ha hb na sum
  have hU := count_mul w hY hY YY
  have nU := aq_live w YY nY nY
  have hW := count_mul w hU hU UU
  have nW := aq_live w UU nU nU
  have choose : ∀ c, rc_count Q e o c → Within Q e o c Y → AbcEarlyHeight Q e o k c →
      ∃ K, rc_count Q e o K ∧ (¬ SameRow Q K o) ∧ Within Q e o K W ∧
        AbcMirrorChoice Q e o k c K := by
    intro c hc cY pick
    obtain ⟨K,choice⟩ := abc_mirror_choice w pick
    obtain ⟨hK,nK,_⟩ := abc_mirror_size w choice
    exact ⟨K,hK,nK,abc_mirror_ceiling w hc hY cY YY UU choice,choice⟩
  obtain ⟨j,u,p,hj,hu,nu,Wp,up,all,R,listed,sep⟩ := abc_mirror_product w
    (AbcEarlyHeight Q e o k) (AbcMirrorChoice Q e o k) live (fun _ => abc_quiet_decide w hk)
    (fun _ _ => abc_quiet_move w) (fun _ _ _ => abc_mirror_move) hY hW nW choose
  have jV : Within Q e o j V := by
    refine few j (fun i c _ _ => R i c) hj ?_ ?_
    · intro i hi ij
      obtain ⟨c,ic,cY,hit⟩ := listed i hi ij
      exact ⟨c,c,c,ic,am_refl,am_refl,cY,k,hk,abc_within_self w k,hit⟩
    exact fun i l c _ _ d _ _ ic ld cd _ _ => sep i l c d ic ld cd
  obtain ⟨v,WV,hv,_⟩ := abc_power w hW nW hV
  have uv := within_trans w up (abc_index_power w hW nW jV Wp WV)
  obtain ⟨m,ret,pass⟩ := abc_return_prefix w hu
  obtain ⟨a,b,ha,aa,bm⟩ := (abc_return_read w).mp ret
  obtain ⟨q,x,hq,hx,xu,z,uq,zx⟩ := residue_exists w ha hu nu
  have ax := residue_symm (residue_add_multiple w hx hu nu hq uq (an_swap w zx))
  have xv := (abc_order w hv hx).resolve_left (fun vx => read_no_back w xu (within_trans w uv vx))
  obtain ⟨y,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,yn⟩ := (an_group w).reversible.toProbeSum.total y e
  refine ⟨x,v,⟨hx,y,n,xx,yn,(abc_return_read w).mpr ⟨x,y,hx,xx,yn⟩,?_⟩,WV,xv⟩
  intro c cY pick
  obtain ⟨_,_,_,_,_,_,_,pt,_⟩ := (abc_common_height w).mp pick
  obtain ⟨K,choice,Ku⟩ := all c (abc_positive w pt).1 cY pick
  obtain ⟨hK,nK,root,_⟩ := abc_mirror_size w choice
  have Km := (pass K hK nK (divisor_within w hK nu Ku)).mpr root
  exact ⟨K,choice,abc_return_move w hK nK ha hx (crt_restrict w hK nK Ku ax) aa xx bm yn Km⟩

/-- Every sufficiently large Y admits a witness below (Y⁴)^V
    with V² < Y. Use the same witness through every smaller cutoff. -/
def AbcMirrorBound (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ V B U W x v, rc_count Q e o V ∧ am_mul Q e o V V B ∧ Smaller Q e o B Y ∧
          am_mul Q e o Y Y U ∧ am_mul Q e o U U W ∧ rpow_at Q e o W V v ∧
          Smaller Q e o x v ∧ ∀ h, Within Q e o h Y → AbcMirrorPass Q e o k h x

theorem abc_mirror_bound (w : rw_marked Q e o f M D P) : AbcMirrorBound Q e o := by
  intro k hk nk
  obtain ⟨_,_,_,_,_,_,_,_,_,_,Z,_,hZ,nZ,all⟩ :=
    (abc_quiet_laws w).2 k e hk nk (count_one w) (am_one_live w)
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  obtain ⟨D',V,_,_,YD,data,few,_⟩ := all Y hY ZY
  obtain ⟨hV,_,_,_,_,_,_,⟨_,B,_,_,_,VV,BY,_⟩,_⟩ := data
  have nY := abc_digits_base_live w (abc_smooth_above w (count_one w) hY
    (divisor_within w (count_one w) nZ ⟨Z,hZ,am_one_left⟩) ZY)
  obtain ⟨U,hU,YY⟩ := cd_mul w hY hY
  obtain ⟨W,_,UU⟩ := cd_mul w hU hU
  have cut : Within Q e o Y D' := ⟨Y,hY,YD⟩
  obtain ⟨x,v,⟨hx,y,n,xx,yn,ret,pass⟩,WV,xv⟩ :=
    abc_mirror_return w hk hY nY YY UU hV (abc_fewer few
      (fun _ _ _ hit => ⟨hit.1,hit.2.1,within_trans w hit.2.2.1 cut,hit.2.2.2⟩))
  exact ⟨V,B,U,W,x,v,hV,VV,BY,YY,UU,WV,xv,fun _ hY' =>
    ⟨hx,y,n,xx,yn,ret,fun c ch pick => pass c (within_trans w ch hY') pick⟩⟩

#print axioms AbcMirrorPass
#print axioms abc_mirror_return
#print axioms AbcMirrorBound
#print axioms abc_mirror_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
