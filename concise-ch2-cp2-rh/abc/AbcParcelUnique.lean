import AbcParcelLast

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

variable {H : X}

theorem abc_parcel_before (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (left : AbcParcelLast Q e o s a b k) (right : AbcParcelLast Q e o s x y i)
    (ax : SameRow Q a x) (by' : SameRow Q b y) : Within Q e o i k := by
  obtain ⟨c,n,r,l,m,_,_,z,v,point,_,sc,kl,lm,_,_,_,cl,sm,vz⟩ := abc_parcel_last w hs ns left
  obtain ⟨d,N,R,j,_,u,t,_,_,other,_,_,ij,_,di,sj,ut,_⟩ := abc_parcel_last w hs ns right
  have cd := (abc_point_unique w point other ax by').1
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  exact abc_parcel_after w hs ns hc nc left.1 sc kl lm cl sm vz ij
    (rpow_move w di (am_rev cd) am_refl am_refl) sj ut

theorem abc_parcel_unique (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (left : AbcParcelLast Q e o s a b k) (right : AbcParcelLast Q e o s x y i)
    (ax : SameRow Q a x) (by' : SameRow Q b y) : SameRow Q k i :=
  count_bound_antisymm w (abc_parcel_before w hs ns right left (am_rev ax) (am_rev by'))
    (abc_parcel_before w hs ns left right ax by')

/-- Count the remaining pair and exponent rows across every positive
    exponent at once. Labels on one such row are deliberately forgotten. -/
theorem abc_parcel_total (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s u)
    (hH : rc_count Q e o H) (table : AbcParcelTable Q e o s s u H) :
    AbcAtMost Q e o H (AbcParcelLast Q e o s) := by
  obtain ⟨R,cover,decode⟩ := table
  intro n T hn all sep
  refine abc_pigeon w (R := fun x i => ∃ a b k, T x a b k ∧ AbcParcelLast Q e o s a b k ∧
    R a b i) hn hH ?_ ?_
  · intro x hx xn
    obtain ⟨a,b,k,tx,last⟩ := all x hx xn
    have keep := last
    obtain ⟨hk,nk,l,j,y,z,kl,hit,_⟩ := keep
    obtain ⟨i,hi,iH,abi⟩ := cover a b (abc_parcel_entry w hk nk kl hs ns ss hit).1
    exact ⟨i,hi,iH,a,b,k,tx,last,abi⟩
  rintro x y i j ⟨a,b,k,tx,left,abi⟩ ⟨A,B,K,ty,right,ABj⟩ ij
  obtain ⟨aA,bB⟩ := decode a b A B i j abi ABj ij
  exact sep x y a b k A B K tx ty aA bB (abc_parcel_unique w hs ns left right aA bB)

#print axioms abc_parcel_before
#print axioms abc_parcel_unique
#print axioms abc_parcel_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
