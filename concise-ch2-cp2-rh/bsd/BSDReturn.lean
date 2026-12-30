import BSDDetection
import BSDVertical
import BSDClass
import BSDFamily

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


/-- No curve or prime is supplied. Both sides are read at every unit
    and every recovered choice of turn. The balance applies to all finite
    orders, while the smooth cubic comparison concerns the selected prime. -/
def BSDResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (∃ i, Turn Q e o i) ∧
  (∀ x y, ∃ a z, ap_value Q e o x y a ∧ am_mul Q e o a a z) ∧
  (∃ u v k l, K u v k ∧ L u v l ∧ am_mul Q e o k l e ∧ BSDHidden Q K L u v ∧
    ∀ x y, BSDHidden Q K L x y ↔ SameCell K L x y u v) ∧
  (∀ x y a k l, ap_value Q e o x y a → K x y k → L x y l →
    ((UnitField Q e o k ∧ UnitField Q e o l) ↔ UnitField Q e o a ∨ BSDHidden Q K L x y) ∧
    (BSDHidden Q K L x y ↔ UnitField Q e o k ∧ UnitField Q e o l ∧ ¬ UnitField Q e o a)) ∧
  ∀ i, Turn Q e o i →
    BSDFamily Q e o K L i ∧
    (∀ a p t, ZRational Q e o a → ProbeTrace Q e o K L i a p t → ro_positive Q e o t) ∧
    ∃ n p q c, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧ IntrinsicSum Q e i p ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
      hs_cube Q e o n c ∧ UnitField Q e o c ∧
      BSDCubic Q e o K L i p n c ∧ BSDChord Q e o K L i p n q c ∧
      (∀ x y a u k, ap_value Q e o x y a → IntrinsicSum Q e a u → K x y k →
        (BSDHidden Q K L x y ↔ IntrinsicSum Q k c o ∧ ¬ UnitField Q e o u) ∧
        (BSDHidden Q K L x y → ∀ b, FibrePoint Q e o b u o ↔ SameRow Q b c)) ∧
      (∀ u y v, FibrePoint Q e o c u y →
        (FibrePoint Q e o c u v ↔ SameRow Q y v ∨ IntrinsicSum Q y v o)) ∧
      (∃ v, UnitField Q e o v ∧ IntrinsicSum Q q v o ∧ FibrePoint Q e o c e v ∧
        ¬ IntrinsicSum Q e n v ∧ ¬ ProbeTrace Q e o K L i o p v) ∧
      (∀ x y a z, ap_value Q e o x y a → am_mul Q e o a a z →
        BSDJunction Q e o K L i p n q x y a z ∧ BSDDetection Q e o K L i p x y a z) ∧
      (∀ x y a u t, ap_value Q e o x y a → IntrinsicSum Q e a u →
        ProbeTrace Q e o K L i a p t →
        (FibrePoint Q e o c u t ↔ BSDHidden Q K L x y ∨ SameRow Q a o ∨ SameRow Q a e)) ∧
      (∃ C, HVSequence Q e o i p C) ∧
      (∀ C, HVSequence Q e o i p C → BSDGraph Q e o K L i p C) ∧
      ∃ x y a z u, BSDHidden Q K L x y ∧ ap_value Q e o x y a ∧ am_mul Q e o a a z ∧
        ProbeTrace Q e o K L i a p o ∧ HVCoefficient Q e o i z p o e ∧
        IntrinsicSum Q e a u ∧ FibrePoint Q e o c u o ∧ ¬ UnitField Q e o u

theorem bsd_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSDResult Q e o K L := by
  obtain ⟨x,y,k,l,xk,xl,kl,hidden,all⟩ := bsd_one_cell w kc lc
  obtain ⟨a,xy,_⟩ := ap_total w x y
  refine ⟨turn_exists w,?_,⟨x,y,k,l,xk,xl,kl,hidden,all⟩,
    fun _ _ _ _ _ => bsd_descent w kc lc,?_⟩
  · intro v r
    obtain ⟨t,vr,_⟩ := ap_total w v r
    obtain ⟨z,tt,_⟩ := am_total w vr.1 t
    exact ⟨t,z,vr,tt⟩
  intro i hi
  have fam := bsd_family w kc lc hi
  obtain ⟨n,_,_,p,_,two,_,_,ei,_,prime,_,pn,_,hp,_⟩ := count_prime_examples w hi
  obtain ⟨q,en⟩ := (an_group w).reversible.toProbeSum.total e n
  obtain ⟨c,cube,_⟩ := denominator_cube w (an_sum_axis w am_unit am_unit two)
  have curve := bsd_cubic w kc lc hi hp pn two cube
  have one := zr_whole w (.inl (count_one w))
  have rat := zr_add w one one two
  have rc : UnitField Q e o c := by
    obtain ⟨_,nn,nd⟩ := id cube
    exact (field_rational w).mpr (zr_mul w rat (zr_mul w rat rat nn) nd)
  have chord := bsd_chord_points w kc lc hi hp pn two en curve
  have read := fun {x y a z} (xa : ap_value Q e o x y a) (az : am_mul Q e o a a z) =>
    bsd_junction w kc lc hi two ei hp pn en xa az
  refine ⟨fam,fun _ _ _ => bsd_rational w kc lc hi,n,p,q,c,two,prime,ei,hp,pn,en,cube,rc,
    curve,chord,fun _ _ _ _ _ => bsd_label w kc curve,fun _ _ _ => bsd_vertical w,
    bsd_missed w kc lc hi hp pn en chord,fun _ _ _ _ val sq =>
      ⟨read val sq,bsd_detection w kc lc hi val sq (read val sq)⟩,
    fun _ _ _ _ _ => bsd_diagonal w kc lc hi hp pn two curve,?_,?_,?_⟩
  · exact ⟨HVNext Q e o (HVId e o) n,fun _ start step => step e (HVId e o) p p n start hp
      (am_one_right w (gaussian_axis w hp.1)) pn⟩
  · intro C seq
    exact bsd_graph w kc lc hi hp fam seq (fun _ _ _ _ val sq => (read val sq).2.2.1 C seq)
  obtain ⟨z,aa,_⟩ := am_total w xy.1 a
  obtain ⟨u,eu⟩ := (an_group w).reversible.toProbeSum.total e a
  obtain ⟨r,un⟩ := (an_group w).reversible.toProbeSum.total u n
  have on := read xy aa
  have trace := on.1.mp hidden
  obtain ⟨_,_,_,_,_,_,_,_,point,_,nonrat⟩ := curve.2 x y a u r xy eu un
  exact ⟨x,y,a,z,u,hidden,xy,aa,trace,(on.2.1 o e).mpr ⟨trace,am_refl⟩,
    eu,point.mpr (.inr hidden),nonrat hidden⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bsd_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSDResult Q e o K L ∧ hs_member K L (BSDResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsd_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSDResult
#print axioms bsd_result
#print axioms bsd_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
