import AbcParcelBand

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

variable {Y Z H N : X}

/-- Spend H positions for each positive label. The height scale Y,
    support s and total number of positions N vary independently. -/
theorem abc_parcel_list (w : rw_marked Q e o f M D P) {S : X → X → X → Prop}
    (hH : rc_count Q e o H) (hN : rc_count Q e o N)
    (table : AbcParcelTable Q e o s Y Z H)
    (test : ∀ a b j, S a b j → AbcParcelSum Q e o s Y Z a b ∧
      rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ ∃ v, am_mul Q e o H j v ∧ Within Q e o v N) :
    AbcAtMost Q e o N S := by
  obtain ⟨R,cover,decode⟩ := table
  intro n T hn all sep
  refine abc_pigeon w (R := fun x y => ∃ a b j i u, T x a b j ∧ R a b i ∧
    IntrinsicSum Q u e j ∧ CountDivision Q e o H y u i) hn hN ?_ ?_
  · intro x hx xn
    obtain ⟨a,b,j,tx,hit⟩ := all x hx xn
    obtain ⟨ab,hj,nj,v,Hj,vN⟩ := test a b j hit
    obtain ⟨i,hi,iH,abi⟩ := cover a b ab
    obtain ⟨u,hu,uj⟩ := (rc_cases hj).resolve_left nj
    obtain ⟨y,hy,div,yv⟩ := abc_append w hH hu hi ⟨e,count_one w,am_one_live w,uj⟩ iH Hj
    have yN := (abc_order w hN hy).resolve_left fun Ny =>
      read_no_back w yv (within_trans w vN Ny)
    exact ⟨y,hy,yN,a,b,j,i,u,tx,abi,uj,div⟩
  rintro x y p q ⟨a,b,j,i,u,tx,abi,uj,div⟩ ⟨A,B,J,I,U,ty,ABI,UJ,div'⟩ pq
  obtain ⟨uU,iI⟩ := abc_decode w hH div div' pq
  obtain ⟨aA,bB⟩ := decode a b A B i I abi ABI iI
  exact sep x y a b j A B J tx ty aA bB ((an_group w).single
    ((ag_rows w uU am_refl am_refl).mp uj) UJ)

/-- In particular, the number of pairs in the whole interval is
    bounded with no restriction on labels other than using the unit. -/
theorem abc_parcel_pairs (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (table : AbcParcelTable Q e o s Y Z H) :
    AbcAtMost Q e o H (fun a b j => AbcParcelSum Q e o s Y Z a b ∧ SameRow Q j e) := by
  refine abc_parcel_list w hH hH table ?_
  rintro a b j ⟨hit,je⟩
  exact ⟨hit,count_move w (count_one w) (am_rev je),fun jo => am_one_live w
    (am_trans (am_rev je) jo),H,am_move w (am_one_right w (cd_axis w hH)) am_refl
      (am_rev je) am_refl,abc_within_self w H⟩

#print axioms abc_parcel_list
#print axioms abc_parcel_pairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
