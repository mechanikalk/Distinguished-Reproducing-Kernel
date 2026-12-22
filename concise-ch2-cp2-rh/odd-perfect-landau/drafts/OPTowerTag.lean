import OPTowerKey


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


/-- Small bases retain their row. Others use the position of
    their length among the prime divisors of B and one of E
    positions for the exponent. -/
def OPTowerTag (Q : X → X → Prop) (e o r B J E : X) (F : X → X → Prop) (q L : X) : Prop :=
  (Smaller Q e o q J ∧ SameRow Q q L) ∨
    (Within Q e o J L ∧ ∃ s i v a b, CountPrime Q e o s ∧ CountDvd Q e o s B ∧
      F s i ∧ rc_count Q e o i ∧ rc_count Q e o v ∧ Smaller Q e o v E ∧
      am_mul Q e o i E a ∧ IntrinsicSum Q a v b ∧ IntrinsicSum Q J b L ∧
      OPTowerKey Q e o r q s v)

theorem op_tower_tag {B J E : X} {F : X → X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hE : rc_count Q e o E) (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p)
    (sep : ∀ s t i j, (CountPrime Q e o s ∧ CountDvd Q e o s B) →
      (CountPrime Q e o t ∧ CountDvd Q e o t B) → F s i → F t j → SameRow Q i j → SameRow Q s t)
    (left : OPTowerTag Q e o r B J E F q l) (right : OPTowerTag Q e o r B J E F p t)
    (lt : SameRow Q l t) : SameRow Q q p := by
  rcases left with ⟨qj,ql⟩|⟨jl,s,i,v,a,b,hs,sb,si,hi,hv,ve,ie,av,jb,low⟩
  · rcases right with ⟨_,pt⟩|⟨jt,_⟩
    · exact am_trans ql (am_trans lt (am_rev pt))
    exact (read_no_back w qj (within_trans w jt ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_rev (am_trans ql lt))⟩)).elim
  rcases right with ⟨pj,pt⟩|⟨_,k,j,u,x,y,hk,kb,kj,hj,hu,ue,je,xu,jy,high⟩
  · exact (read_no_back w pj (within_trans w jl ⟨o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_trans lt (am_rev pt))⟩)).elim
  obtain ⟨ij,vu⟩ := op_orbit_unlabel w hE hi hv ve ie av jb hj hu ue je xu jy lt
  exact op_tower_key_unique w two hr odd hq oq hp op' low high
    (sep s k i j ⟨hs,sb⟩ ⟨hk,kb⟩ si kj ij) vu

#print axioms OPTowerTag
#print axioms op_tower_tag
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
