import BMdReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Read the negative part against the original signed entry. -/
theorem bws_entry (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hl : rc_count Q e o l) (dl : CountDvd Q e o d l)
    (orig : F d x) (read : BNpPart Q e o (BNpFlip Q o F) l d t) :
    (rc_count Q e o x ∧ SameRow Q t o) ∨
      ∃ i r, am_mul Q e o l x i ∧ am_mul Q e o d t r ∧ IntrinsicSum Q i r o := by
  obtain ⟨q,y,_,dq,⟨z,dz,zy⟩,cut⟩ := read.resolve_left (fun miss => miss.1 dl)
  have xy := (ag_rows w (data.2.2 d d z x hd nd am_refl dz orig) am_refl am_refl).mp zy
  rcases cut with ⟨_,qy⟩|⟨⟨a,ha,_,ya⟩,tz⟩
  · obtain ⟨p,lx,_⟩ := am_total w (cd_axis w hl) x
    obtain ⟨r,_,dt⟩ := cd_mul w hd (bnp_count w read)
    exact .inr ⟨p,r,lx,dt,ag_distrib w xy lx (am_compose w dq qy dt)
      (am_zero_right w (cd_axis w hl))⟩
  exact .inl ⟨count_move w ha (an_unique w ya (an_swap w xy)),tz⟩

/-- Positive charge forces the actual power and an unexcluded prime. -/
theorem bws_live_entry (w : rw_marked Q e o f M D P)
    (read : BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t G))) l d v)
    (nv : ¬ SameRow Q v o) :
    ∃ p i j y, CountPrime Q e o p ∧ rpow_at Q e o p i j ∧ am_mul Q e o p j d ∧
      BNpPower Q e o d ∧ BSpAvoid Q e o t d ∧ G d y := by
  obtain ⟨q,z,_,_,⟨y,hit,yz⟩,rule⟩ := read.resolve_left (fun no => nv no.2)
  have mul := (rule.resolve_right (fun no => nv no.2)).2
  have ny : ¬ SameRow Q y o := fun yo =>
    nv ((am_zero w mul).mpr (.inr ((rc_add_zero w yo).mp (an_swap w yz))))
  obtain ⟨pow,raw⟩ := hit.resolve_right (fun bad => ny bad.2)
  obtain ⟨ok,dy⟩ := raw.resolve_left (fun bad => ny bad.2)
  obtain ⟨p,k,hp,pk,nk⟩ := id pow
  obtain ⟨i,j,pj,_,jd⟩ := (rpow_cases pk).resolve_left (fun bad => nk bad.1)
  exact ⟨p,i,j,y,hp,pj,jd,pow,ok,dy⟩

/-- Multiplication by the prime of a nonunit prime power. -/
def BWsNext (Q : X → X → Prop) (e o d j : X) : Prop :=
  ∃ p i, CountPrime Q e o p ∧ rpow_at Q e o p i j ∧ ¬ SameRow Q i o ∧ am_mul Q e o p j d

theorem bws_inj (w : rw_marked Q e o f M D P) (left : BWsNext Q e o a x) (right : BWsNext Q e o b y)
    (xy : SameRow Q x y) : SameRow Q a b := by
  obtain ⟨p,i,hp,pow,_,px⟩ := left
  obtain ⟨q,j,hq,row,nj,qy⟩ := right
  have qx := rpow_move w row am_refl am_refl (am_rev xy)
  have dvd := (multiplicity_support w hq ((multiplicity_power w hq qx q).1 am_refl)).mpr nj
  exact am_congr w px qy (bnp_power_prime w hp pow hq dvd) xy

#print axioms bws_entry
#print axioms bws_live_entry
#print axioms BWsNext
#print axioms bws_inj
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
