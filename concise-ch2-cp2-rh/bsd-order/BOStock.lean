import BOEscape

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
variable {K L : X → X → X → Prop}
variable {g h J : X} {L₀ L₁ : X → Prop}

/-- A scan of the remaining divisor rows. Every divisor failing the
    current test is still available. No decision about rational points
    is needed in the scan. -/
def BOStock (Q : X → X → Prop) (e o J : X) (L : X → Prop) (b : X) : Prop :=
  rc_count Q e o b ∧ ∃ H s, CountRead Q e o H J b s ∧
    (∀ x y, H x → SameRow Q x y → H y) ∧
    ∀ x, BTDivisor Q e o J x → ¬ L x → H x

theorem bo_remove (w : rw_marked Q e o f M D P) (nj : ¬ SameRow Q J o)
    (stock : BOStock Q e o J L₀ b) (law : BNLaw Q e o L₁)
    (keep : ∀ x, L₀ x → L₁ x)
    (dg : BTDivisor Q e o J g) (miss : ¬ L₀ g) (hit : L₁ g) :
    ∃ a, IntrinsicSum Q a e b ∧ BOStock Q e o J L₁ a := by
  obtain ⟨_,H,s,read,move,all⟩ := stock
  have ng : ¬ SameRow Q g o := by
    intro go'
    obtain ⟨_,_,mul⟩ := dg.2
    exact nj ((am_zero w mul).mpr (.inl go'))
  have seen : BQSeen Q e o H J g := ⟨dg.1,ng,divisor_within w dg.1 nj dg.2,all g dg miss⟩
  obtain ⟨a,t,next,ab⟩ := bt_take w read move seen
  refine ⟨a,ab,(count_read_counts w next).2.1,_,t,next,?_,?_⟩
  · exact fun x y h xy => ⟨move x y h.1 xy,fun yg => h.2 (am_trans xy yg)⟩
  exact fun x dx no => ⟨all x dx (fun pass => no (keep x pass)),
    fun xg => no ((bn_same w law xg).mpr hit)⟩

/-- Remove the unit at the outset on both sides. -/
theorem bo_stock (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o J) (read : DivisorRead Q e o J b s) (law : BNLaw Q e o L₀)
    (ab : IntrinsicSum Q a e b) : BOStock Q e o J L₀ a := by
  have move := fun x y (h : CountDvd Q e o x J) (xy : SameRow Q x y) =>
    cd_move w h xy am_refl
  have de : CountDvd Q e o e J := ⟨J,hj,am_one_left⟩
  have seen : BQSeen Q e o (fun x => CountDvd Q e o x J) J e :=
    ⟨count_one w,am_one_live w,divisor_within w (count_one w) read.1 de,de⟩
  obtain ⟨u,t,next,ub⟩ := bt_take w read.2 move seen
  have ua := rc_injective w ub ab am_refl
  have ha := count_move w (count_read_counts w next).2.1 ua
  have copy : CountRead Q e o (fun x => CountDvd Q e o x J ∧ ¬ SameRow Q x e) J a t := by
    rcases count_read_cases next with ⟨jo,uo,to'⟩|⟨p,j,v,hp,prev,pj,step⟩
    · exact (read.1 jo).elim
    refine count_read_next hp prev pj ?_
    rcases step with ⟨hit,ju,vt⟩|⟨miss,ju,vt⟩
    · exact .inl ⟨hit,(ag_rows w am_refl am_refl ua).mp ju,vt⟩
    exact .inr ⟨miss,am_trans ju ua,vt⟩
  refine ⟨ha,_,t,copy,?_,?_⟩
  · exact fun x y h xy => ⟨move x y h.1 xy,fun ye => h.2 (am_trans xy ye)⟩
  have one := law.1 e ⟨e,zr_whole w (.inl (count_one w)),am_one_left⟩
  exact fun x dx no => ⟨dx.2,fun xe => no ((bn_same w law xe).mpr one)⟩

#print axioms BOStock
#print axioms bo_remove
#print axioms bo_stock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
