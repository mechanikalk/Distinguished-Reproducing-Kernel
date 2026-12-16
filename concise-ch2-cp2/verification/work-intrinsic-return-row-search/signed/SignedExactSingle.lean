import SignedExactCommon
import SignedNameReport
import SignedUnitGrowth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- The scalar name test can be applied to complete rows of the one
    table. No separation condition on transverse names is required. -/
theorem hs_exact_row_names (face : hs_face K) (d : Equivalent Q (Links K)) :
    DistinctAxis Q e ↔
      ∀ x y, Radial Q e x → (∀ a z, K x a z ↔ K y a z) → y = x := by
  have g := hs_face_edges face
  constructor
  · intro pin x y rx eq
    apply pin rx
    intro a
    have row : KernelEdges K y a ↔ KernelEdges K x a :=
      exists_congr fun z => exists_congr fun _ => and_congr (eq a z).symm Iff.rfl
    exact (d y a).trans ((g y a).symm.trans (row.trans ((g x a).trans (d x a).symm)))
  intro keep x y rx same
  have xy : SameRow (Links K) x y := fun a =>
    (d x a).symm.trans (((same a).symm).trans (d y a))
  exact keep x y rx (fun a z => hs_face_cells face xy
    (show SameRow (Links K) a a from am_refl) z)

/-- Only one table is quantified. The comparison is with its
    reconstruction from contacts and lengths, including the chart
    test in hs_rebuild. A constant unit row supplies a real entry. -/
theorem hs_exact_fixed_table :
    Concise.ContactInput.datum Q ↔
      ∃ e K, Equivalent Q (Links K) ∧ (∃ a, ∀ t, K a t e) ∧
        (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧
        ∀ x y, Radial Q e x → (∀ a z, K x a z ↔ K y a z) → y = x := by
  refine (op_prior.symm.trans rw_comparison).trans ?_
  constructor
  · rintro ⟨e,w,pin⟩
    obtain ⟨K,d,⟨a,u⟩,fixed,_⟩ := hs_rebuild_at.mp w
    have face := hs_rebuild_fixed.mpr ⟨⟨a,a,e,u a⟩,fixed⟩
    exact ⟨e,K,d,⟨a,u⟩,fixed,(hs_exact_row_names face d).mp pin⟩
  rintro ⟨e,K,d,⟨a,u⟩,fixed,keep⟩
  have face := hs_rebuild_fixed.mpr ⟨⟨a,a,e,u a⟩,fixed⟩
  refine ⟨e,hs_rebuild_at.mpr ⟨K,d,⟨a,u⟩,fixed,?_⟩,(hs_exact_row_names face d).mpr keep⟩
  intro U g v other
  exact hs_rebuild_unique (fun x y => (d x y).symm.trans (g x y)) ⟨a,u⟩ v fixed other

/-- On a carrier with distinct rows, the whole comparison and the
    point test both hold. One correspondence transports *all* entries
    of both old tables. The order is fixed before choosing any probes. -/
theorem hs_exact_separate (h : Concise.ContactInput.datum Q) :
    ∃ (e : X) (K L : X → X → X → Prop) (Y : Type) (U : Y → Y → Y → Prop)
        (F : X → Y → Prop) (E : Y),
      rax_solution Q e K L ∧ DistinctAxis Q e ∧
      (Bridge Q (Links U) F ∨ Bridge Q (Links (hs_dual U)) F) ∧
      F e E ∧ (∀ x y a, Radial Q e x → F x a → F y a → y = x) ∧
      (∀ a b, SameRow (Links U) a b → a=b) ∧
      ir_carry F K U ∧ ir_carry F L (hs_dual U) ∧
      hs_unit U E ∧ WholeComparison U ∧ hs_point_return U ∧
      ∃ f o, ReturnsAt U E f o := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨c,p,_⟩ := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  have idx := hs_name_index c (fun a _ => hs_name_axis c p a e)
  obtain ⟨Y,U,F,E,d,de,sep,k,l,⟨f,o,r⟩,whole,point⟩ := hs_name_separate c idx
  have side : Bridge Q (Links U) F ∨ Bridge Q (Links (hs_dual U)) F := by
    rcases (hs_input_faces s).mp s with left|right
    · exact .inl ⟨d.left,d.right,fun a b => (left _ _).trans (d.edge a b)⟩
    have g := tn_links d.left d.right l
    exact .inr ⟨d.left,d.right,fun a b => (right _ _).trans (g.edge a b)⟩
  have solution := (hs_path_pair r).mp ((hs_point_paths r).mp point)
  refine ⟨e,K,L,Y,U,F,E,s,pin,side,de,?_,sep,k,l,
    (hs_common_unit solution).1.mpr am_refl,whole,point,f,o,r⟩
  intro x y a rx xa ya
  apply pin rx
  rcases side with g|g
  · exact (ir_push_row g ya xa).mpr am_refl
  exact (ir_push_row g ya xa).mpr am_refl

/-- A second criterion uses no reconstruction predicate or supplied
    chart. Only one new table is quantified. Its other face is evaluated
    by the literal symmetry formula. The map must distinguish axial names
    in the supplied relation, but is allowed to identify other names. -/
theorem hs_exact_one_table :
    Concise.ContactInput.datum Q ↔
      ∃ (Y : Type) (U : Y → Y → Y → Prop) (F : X → Y → Prop) (e : X) (E : Y),
        WholeComparison U ∧ hs_point_return U ∧ (∃ a, ∀ t, U a t E) ∧ F e E ∧
        (Bridge Q (Links U) F ∨ Bridge Q (Links (hs_dual U)) F) ∧
        ∀ x y a, Radial Q e x → F x a → F y a → y = x := by
  constructor
  · intro h
    obtain ⟨e,_,_,Y,U,F,E,_,_,d,de,pin,_,_,_,unit,whole,point,_⟩ := hs_exact_separate h
    exact ⟨Y,U,F,e,E,whole,point,unit,de,d,pin⟩
  rintro ⟨Y,U,F,e,E,whole,point,unit,de,d,pin⟩
  obtain ⟨i,f,o,r⟩ := comparison_one.mp whole
  have s := (hs_path_pair r).mp ((hs_point_paths r).mp point)
  have p : DistinctAxis (Links U) i := fun {_ _} rx yx => r.spine.axis rx yx
  have eq := ((hs_exact_units s p).1 E).mp unit
  subst E
  have back {R : Y → Y → Prop} (g : Bridge Q R F)
      (side : Equivalent R (Links U) ∨ Equivalent R (Links (hs_dual U))) :
      Concise.ContactInput.datum Q := by
    obtain ⟨sr,pr,_⟩ := hs_exact_decode s p R side
    refine op_prior.mp (rw_comparison.mpr ⟨e,rw_transfer g.flip de (rax_recover.mp sr).1,?_⟩)
    intro x y rx row
    obtain ⟨u,xu,_,ru⟩ := g.ray de rx
    obtain ⟨v,yv⟩ := g.left y
    have vu := pr ru ((ir_push_row g yv xu).mp row)
    subst v
    exact pin x y u rx xu yv
  rcases d with g|g
  · exact back g (.inl (fun _ _ => Iff.rfl))
  exact back g (.inr (fun _ _ => Iff.rfl))

/-- The placements, the quarter turn, responses approaching the
    threshold, and extension of every nonempty finite batch hold on
    one presentation of this solution. No history is supplied. -/
theorem hs_exact_expansion (h : Concise.ContactInput.datum Q) :
    ∃ (e : X) (K L : X → X → X → Prop) (Y : Type) (U : Y → Y → Y → Prop)
        (F : X → Y → Prop) (E f o : Y) (r : ReturnsAt U E f o),
      rax_solution Q e K L ∧ F e E ∧
      (Bridge Q (Links U) F ∨ Bridge Q (Links (hs_dual U)) F) ∧
      ir_carry F K U ∧ ir_carry F L (hs_dual U) ∧
      WholeComparison U ∧ hs_point_return U ∧
      hs_rectangle (Links U) E ∧ (∃ u, mi_quarter r.spine u) ∧
      (∀ x, ∃ w, Temperature.Response U E f x 3 2 w) ∧
      (∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response U E f x (2^(k+1)+1) (2^(k+1)) w) ∧
      (∀ S : Y → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger U S T) ∧
      ∃ g, pure_record U (pure_record (hs_dual U)
        (hs_geometry (Links U) E o g U (hs_dual U))) := by
  obtain ⟨e,K,L,Y,U,F,E,s,_,d,de,_,_,k,l,_,whole,point,f,o,r⟩ := hs_exact_separate h
  have path := (hs_point_paths r).mp point
  have axis := (hs_path_axis r).mp path
  have heat := (hs_heat_quarter r).mp axis
  exact ⟨e,K,L,Y,U,F,E,f,o,r,s,de,d,k,l,whole,point,
    (hs_exact_return_placements r).mpr heat,heat.1,heat.2,
    ((hs_heat_ceiling r).mp axis).2,(hs_path_growth r).mp path,(hs_path_record r).mp path⟩

/-- Read the original datum back from the recorded geometry and its
    scalar name test. The recorded geometry contains no datum clause.
    An independent proposition Z is recovered exactly at its own strength. -/
theorem hs_exact_record_strength (Z : Prop) :
    (∃ e o f K L, pure_record K (pure_record L
      (DistinctAxis Q e ∧ hs_geometry Q e o f K L ∧
        (∀ A B, pure_chain K L A B → (VerifiedBit K B ↔ A) ∧ (VerifiedBit L B ↔ A)) ∧ Z))) ↔
      Concise.ContactInput.datum Q ∧ Z := by
  constructor
  · rintro ⟨e,o,f,K,L,record⟩
    obtain ⟨pin,g,_,z⟩ := pure_record_read (pure_record_read record)
    exact ⟨hs_exact_criterion.mpr ⟨e,K,L,g.2.1,pin⟩,z⟩
  rintro ⟨h,z⟩
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,g⟩ := hs_report s
  exact ⟨e,o,f,K,L,(au_both (rax_solution_iff.mp s)).mpr ⟨pin,g,hs_exact_readback s,z⟩⟩

/-- A closed instance with the entire geometry and the rule
    for reading back a chain recorded on the selected pair. -/
theorem hs_exact_recorded_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧
      pure_record K (pure_record L (DistinctAxis Q e ∧ hs_geometry Q e o f K L ∧
        ∀ A B, pure_chain K L A B → (VerifiedBit K B ↔ A) ∧ (VerifiedBit L B ↔ A))) := by
  obtain ⟨X,Q,h⟩ := sgl_exists
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,g⟩ := hs_report s
  exact ⟨X,Q,e,o,f,K,L,h,(au_both (rax_solution_iff.mp s)).mpr ⟨pin,g,hs_exact_readback s⟩⟩

#print axioms hs_exact_row_names
#print axioms hs_exact_fixed_table
#print axioms hs_exact_separate
#print axioms hs_exact_one_table
#print axioms hs_exact_expansion
#print axioms hs_exact_record_strength
#print axioms hs_exact_recorded_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
