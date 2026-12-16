import SignedExactProbes
import SignedExactLogic

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- A live reading on any table precludes a carrier on which every
    name is the same. A unit over the blank would make the blank
    contact itself. No geometric assumption is used. -/
theorem hs_exact_bit_distinction (r : ReadsBit K True x) :
    ¬ ∀ y : X, y=o := by
  intro all
  obtain ⟨a,zero,entry⟩ := r.2.mp True.intro
  have xa := (all x).trans (all a).symm
  subst x
  have column : ConstantRow K a a := by
    intro y
    have ya := (all y).trans (all a).symm
    subst y
    exact entry
  exact zero a (.inl ⟨a,a,entry,column⟩)

/-- A one-point blank relation passes the geometric probes. One can
    read a refuted proposition there. No table on it reads a truth.
    This distinguishes the ability to write a formula from the
    internal verification of even one true assertion. -/
theorem hs_exact_null :
    let Q := fun _ _ : Unit => False
    let K := fun _ _ _ : Unit => False
    hs_exact_scan Q () () ∧ ReadsBit K False () ∧
      (¬ ∃ (U : Unit → Unit → Unit → Prop) (x : Unit), ReadsBit U True x) ∧
      ¬ Concise.ContactInput.datum Q := by
  intro Q K
  have all (x : Unit) : x=() := by cases x; rfl
  have zero : Origin (Links K) () := by
    rintro y (⟨_,_,h,_⟩|⟨_,_,h,_⟩) <;> exact h
  refine ⟨hs_exact_scan_class.mpr ⟨fun _ => id,.inr all⟩,
    ⟨.inl zero,⟨False.elim,?_⟩⟩,?_,?_⟩
  · rintro ⟨_,_,h⟩
    exact h
  · rintro ⟨_,_,r⟩
    exact hs_exact_bit_distinction r all
  intro h
  obtain ⟨_,x,y,diff⟩ := hs_exact_scan_datum.mp h
  exact diff ((all x).trans (all y).symm)

/-- Given the relational tests, a reading of True on any table
    suffices. The proof recovers the datum on Q itself and gives
    the reference a contact. Conversely the selected table
    supplies the true reading. -/
theorem hs_exact_live (s : hs_exact_scan Q e o) :
    Concise.ContactInput.datum Q ↔
      ∃ (U : X → X → X → Prop) (x : X), ReadsBit U True x := by
  constructor
  · intro h
    obtain ⟨_,U,_,sol,_⟩ := hs_exact_criterion.mp h
    obtain ⟨x,r,_⟩ := (hs_exact_verified sol True).1.mpr True.intro
    exact ⟨U,x,r⟩
  rintro ⟨_,_,r⟩
  exact (hs_exact_scan_normal s (hs_exact_bit_distinction r)).1

/-- Recover the probe condition on each decoded face at the very
    same normalized mark. No factor or power is supplied. -/
theorem hs_exact_scan_faces (sol : rax_solution Q e K L) (pin : DistinctAxis Q e)
    (zero : Origin Q o) :
    ∃ b c, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        hs_exact_scan R e o ∧ Concise.ContactInput.datum R ∧
        (∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
        ∀ u v i j, Concise.ContactInput.observe R e
          (hs_rescale R e o u (rgc_eval R e o i)) (hs_rescale R e o v (rgc_partner R e o j)) ↔
          u=e ∧ v=e ∧ i=c ∧ j=c := by
  obtain ⟨p,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have eq := pin (rw_exact pin (am_null w)) ((am_is_zero w).mp zero)
  subst p
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  refine ⟨b,c,ee,be,?_⟩
  intro R side
  obtain ⟨sr,pr,hr⟩ := hs_exact_decode sol pin R side
  obtain ⟨⟨_,r⟩,add,_⟩ := hs_exact_frame_return w k l side
  exact ⟨hs_exact_scan_build (rax_input.mpr ⟨e,K,L,sr⟩)
      (pmx_live r.1 (ra_step r)) pr (ra_origin r),
    hr,hs_exact_repeat sol R side,
    hs_exact_four_parameters r pr ((add e e b).mp ee) ((add b e c).mp be)⟩

/-- Fold back the actual initial probes, the tests on both decoded
    faces, all geometric clauses and the rules for truth and comparison.
    The reading on the left need not come from the constructed pair. -/
theorem hs_exact_live_record (s : hs_exact_scan Q e o) :
    (∃ (U : X → X → X → Prop) (x : X), ReadsBit U True x) ↔
      ∃ i f K L, pure_record K (pure_record L (
        hs_exact_scan Q e o ∧ Aligned Q e i ∧ DistinctAxis Q i ∧ hs_geometry Q i o f K L ∧
        hs_exact_scan (Links K) i o ∧ hs_exact_scan (Links L) i o ∧
        (∀ Z W, (Z ↔ W) ↔ ∀ x, ReadsBit K Z x ↔ ReadsBit L W x) ∧
        (∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z)) ∧
        ∃ b c, IntrinsicSum Q i i b ∧ IntrinsicSum Q b i c ∧
          ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
            ∀ u v m n, Concise.ContactInput.observe R i
              (hs_rescale R i o u (rgc_eval R i o m)) (hs_rescale R i o v (rgc_partner R i o n)) ↔
              u=i ∧ v=i ∧ m=c ∧ n=c)) := by
  constructor
  · rintro ⟨_,_,r⟩
    obtain ⟨_,i,ei,mark,pin⟩ := hs_exact_scan_normal s (hs_exact_bit_distinction r)
    obtain ⟨U,V,sol⟩ := un_support.mp mark
    have zero := (hs_exact_scan_parts.mp s).2.1
    obtain ⟨p,f,g⟩ := hs_report sol
    obtain ⟨_,_,_,w⟩ := g.2.2.1
    have eq := pin (rw_exact pin (total_aligned_flip (hs_col_blank zero i)))
      (hs_shift_blank w.1.2.1 zero)
    subst p
    obtain ⟨b,c,ii,bi,read⟩ := hs_exact_scan_faces sol pin zero
    exact ⟨i,f,U,V,(au_both (rax_solution_iff.mp sol)).mpr
      ⟨s,ei,pin,g,(read (Links U) (.inl (fun _ _ => Iff.rfl))).1,
       (read (Links V) (.inr (fun _ _ => Iff.rfl))).1,hs_exact_profile sol,hs_exact_readback sol,
       b,c,ii,bi,fun R side => (read R side).2.2.2⟩⟩
  rintro ⟨i,f,U,V,record⟩
  obtain ⟨_,_,pin,g,_⟩ := pure_record_read (pure_record_read record)
  exact (hs_exact_live s).mp (hs_exact_criterion.mpr ⟨i,U,V,g.2.1,pin⟩)

#print axioms hs_exact_bit_distinction
#print axioms hs_exact_null
#print axioms hs_exact_live
#print axioms hs_exact_scan_faces
#print axioms hs_exact_live_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
