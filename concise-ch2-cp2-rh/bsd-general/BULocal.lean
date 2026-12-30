import BUCount
import BUData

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- Keep the RH column update. Only the displacement varies with
    the local tally. At omitted primes give each positive power zero. -/
def BULocal (Q : X → X → Prop) (e o A B h p k u : X) : Prop :=
  (CountDvd Q e o p h ∧ SameRow Q u o) ∨
  (¬ CountDvd Q e o p h ∧ ∃ N z v, BUCount Q e o A B p N ∧
    IntrinsicSum Q N z o ∧ BQRepeat Q e o p z k u v)

def BUCoeff (Q : X → X → Prop) (e o A B h : X) : X → X → Prop :=
  BUProduct Q e o (BULocal Q e o A B h)

theorem bu_signed (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hz : Whole Q e o z)
    (path : BQRepeat Q e o p z k u v) : Whole Q e o u ∧ Whole Q e o v := by
  refine path (fun _ a b => Whole Q e o a ∧ Whole Q e o b)
    (fun _ _ => ⟨.inl (count_one w),.inl (count_one w)⟩) ?_
  rintro i j a b c d ⟨ha,hb⟩ _ ⟨r,s,za,br,pa,sd⟩
  have hd := whole_add w hb (whole_mul w hz ha za) br
  exact ⟨whole_add w (whole_mul w (.inl hp) ha pa) hd sd,hd⟩

theorem bu_law (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h) :
    BULaw Q e o (BULocal Q e o A B h) := by
  intro p k hp hk
  obtain ⟨N,read,hN,unique⟩ := bu_count w hA hB hp
  obtain ⟨z,Nz⟩ := (an_group w).reversible.onto N o
  have hz := whole_neg w (.inl hN) Nz
  have same : ∀ q R t, SameRow Q p q → BUCount Q e o A B q R →
      IntrinsicSum Q R t o → SameRow Q z t := by
    intro q R t pq obs Rt
    exact an_unique w ((ag_rows w (unique q R pq obs) am_refl am_refl).mp Nz) Rt
  refine ⟨?_,?_,?_⟩
  · rcases cd_decide w hp.1 hh with hit|miss
    · exact ⟨o,.inl ⟨hit,am_refl⟩⟩
    obtain ⟨u,v,path⟩ := bq_repeat w (cd_axis w hp.1) (am_star_axis w (whole_real w hz)) hk
    exact ⟨u,.inr ⟨miss,N,z,v,read,Nz,path⟩⟩
  · rintro u (⟨_,uo⟩|⟨_,R,t,v,obs,Rt,path⟩)
    · exact .inl (rc_null uo)
    exact (bu_signed w hp.1 (bo_whole w hz (same p R t am_refl obs Rt)) path).1
  intro q j u v pq kj left right
  rcases left with ⟨hit,uo⟩|⟨miss,R,t,a,obs,Rt,first⟩
  · exact am_trans uo (am_rev (right.resolve_right
      (fun no => no.1 (cd_move w hit pq am_refl))).2)
  obtain ⟨_,S,r,b,other,Sr,last⟩ := right.resolve_left
    (fun yes => miss (cd_move w yes.1 (am_rev pq) am_refl))
  exact (bx_repeat_unique w first last pq
    (am_trans (am_rev (same p R t am_refl obs Rt)) (same q S r pq other Sr)) kj).1

#print axioms BULocal
#print axioms BUCoeff
#print axioms bu_signed
#print axioms bu_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
