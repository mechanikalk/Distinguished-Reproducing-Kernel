import RHSpokeGauge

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

theorem insertion_examples (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    MirrorInsertion Q e o f e e e ∧ ∃ i, Turn Q e o i ∧ ¬ MirrorInsertion Q e o f e e i := by
  obtain ⟨first,i,q,hi,second,ne⟩ := mirror_examples w pin k' l'
  exact ⟨(insertion_iff w pin (am_one_live w) first).mpr rfl,i,hi,
    fun h => ne ((insertion_iff w pin (am_one_live w) second).mp h)⟩

def CycleLaws (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) :=
  (∀ a b c q, ¬ SameRow Q a o → MirrorReading Q e o f a b c q →
    (MirrorInsertion Q e o f a b c ↔ q = o)) ∧
  (MirrorInsertion Q e o f e e e ∧ ∃ i, Turn Q e o i ∧ ¬ MirrorInsertion Q e o f e e i) ∧
  ∀ (ι : Type) (α : ι) F, EdgeWord Q e o α α F →
    (∀ sign A x, CycleProduct Q e o sign A F x →
      (Aligned Q e x ∧ ¬ SameRow Q x o) ∧
      (∀ y, CycleProduct Q e o sign A F y → x = y) ∧
      (∀ B, (∀ i, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (A i) (B i)) →
        CycleProduct Q e o sign B F x) ∧
      (∀ B R y, hs_reversal Q e o sign R → (∀ i, R (A i) (B i)) → am_star Q e o x y →
        CycleProduct Q e o sign B F y) ∧
      ((∀ i, ∃ d, hs_form Q e o sign (A i) (A i) d ∧ ro_positive Q e o d) →
        (∀ y, F (Amplitude Q e o (fun i j => hs_form Q e o sign (A i) (A j))) y ↔ y = x) ∧
        (∃ n, NormAt Q e o x n ∧ F (fun i j => GramCross Q e o sign (A i) (A j) (A j) (A i)) n) ∧
        ∀ δ, (∀ i, ¬ hs_form Q e o sign (A δ) (A i) o) →
          ∃ y z, F (fun i _ => GramCross Q e o sign (A δ) (A i) (A i) (A δ)) y ∧
            F (fun i j => CycleTriangle Q e o sign (A δ) (A i) (A j)) z ∧
            ro_positive Q e o y ∧ am_mul Q e o x y z ∧ ¬ SameRow Q z o)) ∧
    (∀ Y : ι → X, Visits e F (fun i j => ¬ hs_pair Q e o true e (Y i) e (Y j) o) →
      ∃ x r, CycleProduct Q e o true (fun i => (e,Y i)) F x ∧ hs_cube Q e o x r ∧
        ∀ y, F (Amplitude Q e o (fun i j => K (Y i) (Y j))) y ↔ y = r) ∧
    ∀ Y : ι → X, (∀ i, rball Q e o (Y i)) →
      ∃ x r t, CycleProduct Q e o false (fun i => (e,Y i)) F x ∧ hs_cube Q e o x r ∧
        am_mul Q e o r t e ∧ ∀ y, F (Amplitude Q e o (fun i j => L (Y i) (Y j))) y ↔ y = t

theorem cycle_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) : CycleLaws Q e o f K L := by
  refine ⟨fun _ _ _ _ => insertion_iff w pin,insertion_examples w pin k' l',?_⟩
  intro ι α F path
  refine ⟨?_,?_,?_⟩
  · intro sign A x h
    exact ⟨cycle_live w path h,fun _ => cycle_unique w pin path h,
      fun _ change => cycle_descent w pin path change h,
      fun _ _ _ law rel xy => (cycle_reverse w pin path law rel xy).mp h,
      fun diag => ⟨cycle_amplitude w pin path diag h,cycle_norm w pin path diag h,
        fun _ spoke => based_triangles w pin path diag spoke h⟩⟩
  · intro Y live
    obtain ⟨x,h⟩ := (compact_cycle w path (Y:=Y)).mpr live
    obtain ⟨r,cube,val⟩ := compact_holonomy w pin k' path h
    exact ⟨x,r,h,cube,val⟩
  intro Y ball
  obtain ⟨x,h⟩ := ball_cycle w path ball
  obtain ⟨r,t,cube,inv,val⟩ := partner_holonomy w pin l' path ball h
  exact ⟨x,r,t,h,cube,inv,val⟩

theorem cycles_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ CycleLaws Q e o f K L ∧
      hs_member K L (CycleLaws Q e o f K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have law := cycle_laws w pin k' l'
  exact ⟨e,o,f,K,L,ra_origin w,hs_at_pair sol pin,law,(hs_member_rule sol _).mp law⟩

theorem cycle_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ CycleLaws Q e o f K L ∧
      hs_member K L (CycleLaws Q e o f K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,cycles_from_datum h⟩

#print axioms insertion_examples
#print axioms CycleLaws
#print axioms cycle_laws
#print axioms cycles_from_datum
#print axioms cycle_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
