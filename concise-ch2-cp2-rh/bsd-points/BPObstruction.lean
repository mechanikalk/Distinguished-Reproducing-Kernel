import BPTriple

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


variable {g h A B C R S U V W Y Z : X}

/-- A proposed abscissa from a rational first contact, using only
    the sum of the abscissas. No point at z or trace condition is supplied. -/
def BPFromContact (Q : X → X → Prop) (e o c z : X) : Prop :=
  ∃ x y m l u, ZRational Q e o x ∧ ZRational Q e o y ∧ FibrePoint Q e o c x y ∧
    BPContact Q e o m x y ∧ IntrinsicSum Q x x l ∧ IntrinsicSum Q l z u ∧
    am_mul Q e o m m u

theorem bp_from (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (pt : FibrePoint Q e o c x y) (contact : BPContact Q e o m x y)
    (third : BPThird Q e o n c m d x x z) : BPFromContact Q e o c z := by
  obtain ⟨l,u,xx,lz,mm⟩ := third.1
  exact ⟨x,y,m,l,u,rx,ry,pt,contact,xx,lz,mm⟩

/-- Existence at every live ordinate, and necessity even when only
    incidence, contact and the two distinct abscissas are supplied. -/
theorem bp_attain (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c x y)
    (ny : ¬ SameRow Q y o) :
    ∃ m d z, BPContact Q e o m x y ∧ BPLineAt Q e o n m d x y ∧
      BPThird Q e o n c m d x x z ∧ BPFromContact Q e o c z ∧
      ∀ U V p' q', ¬ SameRow Q U x → BPContact Q e o p' x y →
        BPLineAt Q e o n p' q' x y → BPLineAt Q e o n p' q' U V →
        FibrePoint Q e o c U V → SameRow Q U z := by
  obtain ⟨m,d,z,_,_,_,line,hit,third,uniq,_⟩ :=
    (bp_double w kc lc hi hp pn two en curve rx ry pt).2.mpr ny
  refine ⟨m,d,z,hit,line,third,bp_from rx ry pt hit third,?_⟩
  intro U V p' q' ne cont first last onU
  have eq := uniq p' cont
  obtain ⟨_,_,xr,mr,gd⟩ := id line
  obtain ⟨_,_,xs,ps,hq⟩ := first
  have prod := am_congr w mr ps eq ((an_group w).single xr xs)
  have dq := (an_group w).cancel ((ag_rows w prod am_refl am_refl).mp gd) hq am_refl
  obtain ⟨_,_,ut,pT,oq⟩ := last
  have alt : BPLineAt Q e o n m d U V :=
    ⟨_,_,ut,am_move w pT (am_rev eq) am_refl am_refl,(ag_rows w am_refl (am_rev dq) am_refl).mp oq⟩
  obtain ⟨_,_,⟨_,uu,_⟩,_⟩ := id onU
  have options := (third.2.2.2 U (ad_axis w uu)).mp ⟨V,alt,onU⟩
  exact (options.resolve_left ne).resolve_left ne

/-- A tangent contributes the same first two traces. Since they are
    positive, the square product test forces a square third trace. -/
theorem bp_obstruction (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (from' : BPFromContact Q e o c z) :
    ZRational Q e o z ∧ (∃ v, ZRational Q e o v ∧ FibrePoint Q e o c z v) ∧
      ∀ t, BPTrace Q e o K L i p z t → BPSquare Q e o t := by
  obtain ⟨x,y,m,l,u,rx,ry,pt,hit,xx,lz,mm⟩ := from'
  have ny := bp_contact_live w curve.1 pt hit
  obtain ⟨M',d,Z,_,rd,rz,line,contact,third,uniq,_⟩ :=
    (bp_double w kc lc hi hp pn two en curve rx ry pt).2.mpr ny
  obtain ⟨_,_,xx',lz',mm'⟩ := third.1
  have eq := uniq m hit
  have Zz := (an_group w).cancel ((ag_rows w ((an_group w).single xx' xx) am_refl am_refl).mp lz')
    lz (am_congr w mm' mm eq eq)
  have one := zr_whole w (.inl (count_one w))
  have rat := zr_mul w one rz (am_move w am_one_left am_refl am_refl Zz)
  obtain ⟨v,rv,_,⟨_,_,⟨_,zz,zc⟩,vv,add⟩⟩ := third.2.2.1
  refine ⟨rat,⟨v,rv,_,_,⟨_,am_move w zz Zz Zz am_refl,am_move w zc Zz am_refl am_refl⟩,vv,add⟩,?_⟩
  rintro t ⟨a,ea,tr⟩
  have read : BPTrace Q e o K L i p Z t := ⟨a,(ag_rows w am_refl am_refl (am_rev Zz)).mp ea,tr⟩
  obtain ⟨A,tx,all⟩ := bp_read w kc lc hi hp pn two en rx
  have facts := all A tx
  obtain ⟨h,aa,_⟩ := am_total w (zr_axis w facts.2.1) A
  obtain ⟨_,ht,_⟩ := am_total w (am_closed w aa (ad_axis w aa)) t
  obtain ⟨D,rD,dd⟩ := bp_triple w kc lc hi hp pn two en curve nn qj rx ry pt rx ry pt rd line
    line (.inr contact) rz third tx tx read aa ht
  exact bp_square_distance w facts.2.1 rD facts.2.2.2 aa ht dd

#print axioms BPFromContact
#print axioms bp_from
#print axioms bp_attain
#print axioms bp_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
