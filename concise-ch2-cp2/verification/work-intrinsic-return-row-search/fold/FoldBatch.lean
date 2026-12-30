import FoldRenew
import FoldStore
import SignedColumnCriterion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}

variable {S : X → Prop}

/-- Assemble finitely many pairs of witnesses by finite insertion.
    No operation choosing a witness for all inputs is required. -/
theorem hs_repeat_pack {B : X → X → X → Prop} (fin : Batch S)
    (supply : ∀ x, S x → ∃ y u, B x y u) :
    ∃ T, Batch T ∧ ∀ x, S x → ∃ y u, T y ∧ T u ∧ B x y u := by
  obtain ⟨V,steps,read⟩ := fin
  let goal (U : X → Prop) := (∀ x, U x → S x) →
    ∃ T, Batch T ∧ ∀ x, U x → ∃ y u, T y ∧ T u ∧ B x y u
  have all : goal V := by
    refine steps goal ?_ ?_
    · intro _
      exact ⟨fun _ => False,⟨_,fun _ init _ => init,fun _ => Iff.rfl⟩,
        fun _ miss => miss.elim⟩
    intro U x ih sub
    obtain ⟨T,ft,get⟩ := ih (fun z h => sub z (.inl h))
    obtain ⟨y,u,b⟩ := supply x (sub x (.inr rfl))
    refine ⟨_,Release.insert u (Release.insert y ft),?_⟩
    rintro z (uz|rfl)
    · obtain ⟨v,t,tv,tt,hit⟩ := get z uz
      exact ⟨v,t,.inl (.inl tv),.inl (.inl tt),hit⟩
    exact ⟨y,u,.inl (.inr rfl),.inr rfl,b⟩
  obtain ⟨T,ft,get⟩ := all (fun x hx => (read x).mpr hx)
  exact ⟨T,ft,fun x sx => get x ((read x).mp sx)⟩

/-- The ordinary answers on both faces form a finite batch on the
    original carrier. Distinctness is required only for scalars. -/
theorem hs_repeat_outputs (sol : rax_solution Q e K L) (pin : DistinctAxis Q e)
    (fin : Batch S) :
    Batch (fun z => S z ∨ cl_emits K S z ∨ cl_emits L S z) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have face {U : X → X → X → Prop}
      (side : (∀ x y z, U x y z ↔ ac_compact Q e o x y z) ∨
              (∀ x y z, U x y z ↔ ac_partner Q e o x y z)) :
      Batch (cl_emits U S) := by
    have cell (p : X × X) : ∃ a, ∀ b, U p.1 p.2 b ↔ b=a := by
      obtain ⟨a,h,read⟩ := hs_output_rows w side p.1 p.2
      obtain ⟨_,r,_⟩ := hs_output_rows w side p.2 p.1
      have ea := am_star_axis w (hs_output_star w side h r)
      exact ⟨a,fun b => ⟨fun g => pin (rw_exact pin ea) (am_rev ((read b).mp g)),
        fun eq => eq.symm ▸ h⟩⟩
    have image := script_sign_image (cl_pairs fin fin) (fun p z => U p.1 p.2 z)
      (fun p _ => by
        obtain ⟨a,t⟩ := cell p
        exact ⟨a,(t a).mpr rfl⟩)
      (fun p _ a b ha hb => by
        obtain ⟨_,t⟩ := cell p
        exact ((t a).mp ha).trans ((t b).mp hb).symm)
    apply Release.reindex image
    intro z
    exact ⟨fun ⟨x,y,sx,sy,h⟩ => ⟨(x,y),⟨sx,sy⟩,h⟩,
      fun ⟨p,c,h⟩ => ⟨_,_,c.1,c.2,h⟩⟩
  exact cl_union fin (cl_union (face (.inl k)) (face (.inr l)))

/-- One finite enlargement simultaneously keeps all old triples,
    holds both sets of answers, and realizes every old scalar profile
    at a row distinguished from all ordinary answers by a new contact. -/
theorem hs_repeat_batch (datum : Concise.ContactInput.datum Q) :
    ∃ e o K L, pure_record K (pure_record L (
      rax_solution Q e K L ∧ hs_exact_local Q e o ∧
      (∀ S : X → Prop, Batch S →
        let A := fun z => S z ∨ cl_emits K S z ∨ cl_emits L S z
        ∃ T, Batch T ∧ (∀ z, A z → T z) ∧
          (∀ x y z, S x → S y →
            (Growth.Seen K T x y z ↔ K x y z) ∧ (Growth.Seen L T x y z ↔ L x y z)) ∧
          ∀ x, S x → ∃ y u, T y ∧ T u ∧ Q y u ∧ (∀ z, A z → ¬ Q z u) ∧
            ∀ v, Aligned Q e v → (Q x v ↔ Q y v) ∧
              ∀ z, (K x v z ↔ K y v z) ∧ (L x v z ↔ L y v z) ∧
                (K v x z ↔ K v y z) ∧ (L v x z ↔ L v y z)) ∧
      ∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z))) := by
  obtain ⟨i,j,_,U,V,proof⟩ := hs_repeat_return datum
  obtain ⟨sol,s,make,back⟩ := pure_record_read (pure_record_read proof)
  have pin : DistinctAxis Q i :=
    (hs_exact_exchange_joint s.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1).1
  refine ⟨i,j,U,V,(au_both (rax_solution_iff.mp sol)).mpr ⟨sol,s,?_,back⟩⟩
  intro S fin A
  have fa : Batch A := hs_repeat_outputs sol pin fin
  let B (x y u : X) := Q y u ∧ (∀ z, A z → ¬ Q z u) ∧
    ∀ v, Aligned Q i v → (Q x v ↔ Q y v) ∧
      ∀ z, (U x v z ↔ U y v z) ∧ (V x v z ↔ V y v z) ∧
        (U v x z ↔ U v y z) ∧ (V v x z ↔ V v y z)
  have supply (x : X) (_ : S x) : ∃ y u, B x y u := by
    obtain ⟨_,_,y,u,_,_,_,hit,miss,cells⟩ := make A fa x
    exact ⟨y,u,hit,miss,cells⟩
  obtain ⟨C,fc,pack⟩ := hs_repeat_pack fin supply
  refine ⟨_,cl_union fa fc,fun _ => Or.inl,?_,?_⟩
  · intro x y z sx sy
    exact ⟨⟨fun h => h.2.2.2,fun h => ⟨.inl (.inl sx),.inl (.inl sy),
      .inl (.inr (.inl ⟨x,y,sx,sy,h⟩)),h⟩⟩,
      ⟨fun h => h.2.2.2,fun h => ⟨.inl (.inl sx),.inl (.inl sy),
      .inl (.inr (.inr ⟨x,y,sx,sy,h⟩)),h⟩⟩⟩
  intro x sx
  obtain ⟨y,u,cy,cu,b⟩ := pack x sx
  exact ⟨y,u,.inr cy,.inr cu,b⟩

/-- A test of successive finite records on the original relation.
    There are no kernel, chart or arithmetic hypotheses in this test. -/
theorem hs_repeat_extension :
    Concise.ContactInput.datum Q ↔
    ∃ e o, hs_exact_local Q e o ∧
      ∀ S : X → Prop, Batch S → ∃ T, Batch T ∧ (∀ z, S z → T z) ∧
        ∀ x, S x → ∃ y u, T y ∧ T u ∧ Q y u ∧ (∀ z, S z → ¬ Q z u) ∧
          ∀ v, Aligned Q e v → (Q x v ↔ Q y v) := by
  constructor
  · intro datum
    obtain ⟨i,j,_,_,proof⟩ := hs_repeat_batch datum
    obtain ⟨_,s,grow,_⟩ := pure_record_read (pure_record_read proof)
    refine ⟨i,j,s,?_⟩
    intro S fin
    obtain ⟨T,ft,keep,_,all⟩ := grow S fin
    refine ⟨T,ft,fun z h => keep z (.inl h),?_⟩
    intro x sx
    obtain ⟨y,u,ty,tu,yu,miss,cells⟩ := all x sx
    exact ⟨y,u,ty,tu,yu,fun z h => miss z (.inl h),fun v ev => (cells v ev).1⟩
  rintro ⟨i,j,s,grow⟩
  refine hs_repeat_datum.mpr ⟨i,j,s,?_⟩
  intro S fin x
  obtain ⟨_,_,_,all⟩ := grow _ (Release.insert x fin)
  obtain ⟨y,u,_,_,hit,miss,agree⟩ := all x (.inr rfl)
  exact ⟨y,u,hit,fun z h => miss z (.inl h),agree⟩

/-- Realize a strict extension and read back the rule governing finite
    extensions on the same ordered pair of tables. -/
theorem hs_repeat_model :
    ∃ (Y : Type) (R : Y → Y → Prop) (e o : Y) (K L : Y → Y → Y → Prop),
      pure_record K (pure_record L (
        rax_solution R e K L ∧ hs_exact_local R e o ∧
        (∀ S : Y → Prop, Batch S → (∃ x, S x) →
          ∃ T, Batch T ∧ (∀ z, S z ∨ cl_emits K S z ∨ cl_emits L S z → T z) ∧
            ∃ x y u, S x ∧ T y ∧ T u ∧ R y u ∧
              (∀ z, S z ∨ cl_emits K S z ∨ cl_emits L S z → ¬ R z u) ∧
              (∀ t, Aligned R e t → (R x t ↔ R y t))) ∧
        ∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z))) := by
  obtain ⟨Y,R,d⟩ := sgl_exists
  obtain ⟨i,j,U,V,proof⟩ := hs_repeat_batch d
  obtain ⟨sol,s,grow,back⟩ := pure_record_read (pure_record_read proof)
  refine ⟨Y,R,i,j,U,V,(au_both (rax_solution_iff.mp sol)).mpr ⟨sol,s,?_,back⟩⟩
  rintro S fin ⟨x,sx⟩
  obtain ⟨T,ft,keep,_,all⟩ := grow S fin
  obtain ⟨y,u,ty,tu,yu,miss,copy⟩ := all x sx
  exact ⟨T,ft,keep,x,y,u,sx,ty,tu,yu,miss,fun t g => (copy t g).1⟩

#print axioms hs_repeat_pack
#print axioms hs_repeat_outputs
#print axioms hs_repeat_batch
#print axioms hs_repeat_extension
#print axioms hs_repeat_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
