import SignedExactSingle
import SignedHeatFailures
import SignedOrbitReport
import SignedPathModels
import SignedPrior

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

variable {X : Type} {e f o : X} {K : X → X → X → Prop}

/-- The mark and both old tables in the existential can be unrelated
    to the proposed return. Interchange holds at every live direction.
    Recover it at the actual unit and retain every entry of K. -/
theorem hs_exact_restore_mark (r : ReturnsAt K e f o) :
    (∃ i U V, rax_solution (Links K) i U V) ↔
      rax_solution (Links K) e K (hs_dual K) := by
  constructor
  · rintro ⟨i,U,V,s⟩
    have t := hs_orbit_all s e r.spine.unit
    exact (hs_path_pair r).mp ((hs_point_paths r).mp ((hs_orbit_point r).mp t))
  exact fun s => ⟨e,K,hs_dual K,s⟩

/-- The comparison supplies separation on its own axis. This removes
    the need for an independent condition on the names of scalars. -/
theorem hs_exact_admission (r : ReturnsAt K e f o) :
    Concise.ContactInput.datum (Links K) ↔ rax_solution (Links K) e K (hs_dual K) := by
  constructor
  · intro h
    obtain ⟨i,U,V,s,_⟩ := hs_exact_criterion.mp h
    exact (hs_exact_restore_mark r).mp ⟨i,U,V,s⟩
  intro s
  exact hs_exact_criterion.mpr ⟨e,K,hs_dual K,s,fun {_ _} rx yx => r.spine.axis rx yx⟩

/-- The converse from rows to the named datum now holds specifically
    on links of a table passing the whole comparison. -/
theorem hs_exact_admission_rows (whole : WholeComparison K) :
    Concise.ContactInput.datum (Links K) ↔ Concise.ContactInput.rows (Links K) := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  exact (hs_exact_admission r).trans ((hs_exact_restore_mark r).symm.trans rax_input.symm)

/-- Arbitrarily changing the carrier through a total contact
    correspondence cannot produce a missing solution. -/
theorem hs_exact_admission_bridge {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
    (whole : WholeComparison K) (b : Bridge (Links K) R F) :
    Concise.ContactInput.datum (Links K) ↔ ∃ i U V, rax_solution R i U V :=
  (hs_exact_admission_rows whole).trans ((rw_natural b).trans rax_input)

/-- The reflected column test supplies exactly the remaining condition
    on this unmarked table. -/
theorem hs_exact_admission_point (whole : WholeComparison K) :
    Concise.ContactInput.datum (Links K) ↔ hs_point_return K := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  exact (hs_exact_admission r).trans ((hs_path_pair r).symm.trans (hs_point_paths r).symm)

/-- The six placements at this mark work exactly when the named
    condition holds on the unmarked links. -/
theorem hs_exact_admission_rectangle (r : ReturnsAt K e f o) :
    Concise.ContactInput.datum (Links K) ↔ hs_rectangle (Links K) e :=
  (hs_exact_admission r).trans ((hs_heat_pair r).symm.trans
    ((hs_heat_quarter r).trans (hs_exact_return_placements r).symm))

/-- A single answer reconstructed from the contacts and lengths recovers
    the entire named condition. The chart test in hs_rebuild is essential.
    If the condition holds, the reconstruction returns exactly K. -/
theorem hs_exact_admission_cell (whole : WholeComparison K) (x y z : X) :
    hs_rebuild K x y z ↔ Concise.ContactInput.datum (Links K) ∧ K x y z := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  have restore (h : Concise.ContactInput.datum (Links K)) :=
    hs_rebuild_kept (hs_face_of ((hs_exact_admission r).mp h)).1 x y z
  constructor
  · intro hit
    obtain ⟨i,_,_,a,b,M,D,P,w⟩ := hs_prior_usable.mp ⟨x,y,z,hit⟩
    have h := (hs_exact_admission_rows whole).mpr (rw_literal.mpr ⟨i,a,b,M,D,P,w⟩)
    exact ⟨h,(restore h).mp hit⟩
  exact fun h => (restore h.1).mpr h.2

theorem hs_exact_admission_nonempty (whole : WholeComparison K) :
    (∃ x y z, hs_rebuild K x y z) ↔ (∀ x y z, hs_rebuild K x y z ↔ K x y z) := by
  constructor
  · rintro ⟨x,y,z,hit⟩ a b c
    have h := ((hs_exact_admission_cell whole x y z).mp hit).1
    exact (hs_exact_admission_cell whole a b c).trans ⟨And.right,fun u => ⟨h,u⟩⟩
  intro fixed
  obtain ⟨i,_,a,r⟩ := comparison_one.mp whole
  exact ⟨a,a,i,(fixed a a i).mpr (r.1.1 a)⟩

/-- A single productive reply is tested on two old names at a time.
    Every old answer occurs in the enlarged store. The stored pair
    comparisons in cl_larger supply more than strict growth alone. -/
theorem hs_exact_admission_pairs :
    (WholeComparison K ∧ Concise.ContactInput.datum (Links K)) ↔
      ∃ L, FullReply K L ∧ ∀ a b, ∃ T,
        cl_larger K (fun z => z=a ∨ z=b) T ∧
        ∀ z, L a b z ↔ T z ∧ K a b z := by
  constructor
  · rintro ⟨whole,h⟩
    obtain ⟨L,reply,grow⟩ := Release.one_reply.mp whole
    have same := (Release.recover grow).1
    obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
    have extend := (hs_path_growth r).mp ((hs_path_pair r).mpr ((hs_exact_admission r).mp h))
    refine ⟨L,reply,?_⟩
    intro a b
    obtain ⟨T,step⟩ := extend _ (Release.insert b (Release.single a)) ⟨a,.inl rfl⟩
    refine ⟨T,step,?_⟩
    intro z
    apply (same a b z).symm.trans
    exact ⟨fun l => ⟨step.2.1 z (.inr ⟨a,b,.inl rfl,.inr rfl,l⟩),l⟩,And.right⟩
  rintro ⟨L,⟨i,j,k,trial,_,rfl⟩,store⟩
  have r : ReturnsAt K i j k := by
    refine ⟨trial,?_⟩
    intro a b z
    obtain ⟨T,step,read⟩ := store a b
    exact ⟨fun h => (read z).mpr ⟨step.2.1 z (.inr ⟨a,b,.inl rfl,.inr rfl,h⟩),h⟩,
      fun h => ((read z).mp h).2⟩
  have grow := (cl_two_iff r r.spine.unit).mp (fun b => by
    obtain ⟨T,step,_⟩ := store i b
    exact ⟨T,step⟩)
  exact ⟨datum_full r.datum,(hs_exact_admission r).mpr
    ((hs_path_pair r).mp ((hs_path_growth r).mpr grow))⟩

/-- Both tests of the same unit succeed before asking for the axis
    to close. Only that coefficient returns the answer graph or the
    direct image of all three positions. -/
theorem hs_exact_admission_scale (r : ReturnsAt K e f o) (c : X) :
    ((∀ x y z, hs_rescale (Links K) e o c K x y z ↔ K x y z) ↔ c=e) ∧
    ((∀ x y z, hs_scale_table (Links K) e o c K x y z ↔ K x y z) ↔ c=e) := by
  have one := hs_exact_start_unit (dual_tests_start.mp (links_tests r.datum))
  have pin {x y z t} (h : K x y z) (row : SameRow (Links K) z t) : t=z :=
    r.spine.axis (r.expand.label_axis ⟨x,y,h⟩) (fun a => (row a).symm)
  constructor
  · constructor
    · intro eq
      exact datum_functional r.datum o o c e (hs_exact_constant r.1.1 eq o) (r.1.1 o)
    rintro rfl x y z
    refine ⟨?_,hs_exact_retain⟩
    rintro ⟨t,h,m⟩
    exact (pin h ((one _ _).mp m)).symm ▸ h
  constructor
  · intro eq
    obtain ⟨_,_,_,_,_,_,act⟩ := (eq o o e).mpr (r.1.1 o)
    have keep := hs_exact_anchor_scale (o := o) (Q := Links K) (fun i _ h => (r.spine.origin i h).elim) act
    have hit := (eq o o c).mp ⟨o,o,e,r.1.1 o,keep,keep,hs_exact_factor act⟩
    exact datum_functional r.datum o o c e hit (r.1.1 o)
  rintro rfl
  apply (hs_exact_stable one K).mpr
  intro i j k x y z hit a b d
  have keep := (r.rows.2.2 a b k).mp hit
  exact (pin hit d).symm ▸ keep

/-- A failure at this mark cannot be repaired by changing the mark,
    changing both tables, or passing to another presentation of the
    contacts. It coexists with exact unit tests and strict finite growth. -/
theorem hs_exact_admission_failure (r : ReturnsAt K e f o)
    (no : ¬ rax_solution (Links K) e K (hs_dual K)) :
    WholeComparison K ∧
    (∀ c, ((∀ x y z, hs_rescale (Links K) e o c K x y z ↔ K x y z) ↔ c=e) ∧
      ((∀ x y z, hs_scale_table (Links K) e o c K x y z ↔ K x y z) ↔ c=e)) ∧
    (∃ d, am_mul (Links K) e o d d e ∧ ¬ SameRow (Links K) d e) ∧
    (∀ S : X → Prop, Batch S → (∃ x, S x) →
      Batch (Growth.Step K S) ∧
      (∀ x y z, S x → S y → S z →
        (Growth.Seen K (Growth.Step K S) x y z ↔ Growth.Seen K S x y z)) ∧
      ∃ x y, S x ∧ Growth.Seen K (Growth.Step K S) x x y ∧
        ∀ w, S w → ¬ SameRow (Links K) y w) ∧
    ¬ Concise.ContactInput.datum (Links K) ∧
    ¬ hs_rectangle (Links K) e ∧ ¬ hs_point_return K ∧
    (∀ x y z, ¬ hs_rebuild K x y z) ∧
    (¬ ∃ i U V, rax_solution (Links K) i U V) ∧
    ∀ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop),
      Bridge (Links K) R F → ¬ ∃ i U V, rax_solution R i U V := by
  have whole := datum_full r.datum
  have miss : ¬ Concise.ContactInput.datum (Links K) := fun h => no ((hs_exact_admission r).mp h)
  exact ⟨whole,hs_exact_admission_scale r,
    hs_exact_start_sign (dual_tests_start.mp (links_tests r.datum)),
    fun _ fs live => hs_strict_stage r fs live,miss,
    fun h => miss ((hs_exact_admission_rectangle r).mpr h),
    fun h => miss ((hs_exact_admission_point whole).mpr h),
    fun x y z hit => miss (((hs_exact_admission_cell whole x y z).mp hit).1),
    fun h => no ((hs_exact_restore_mark r).mp h),
    fun _ _ _ b h => miss ((hs_exact_admission_bridge whole b).mpr h)⟩

/-- The response at every point does not supply the ordered products.
    This example fixes its scale on both tests and grows at every
    nonempty finite stage, yet its contacts support no solution. -/
theorem hs_exact_real_separation :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Expands K K ∧ History.Continues K e f o ∧ joint_bound K e f o ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (¬ ∃ d, ordered_products r.spine d) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      WholeComparison K ∧
      (∀ c, ((∀ x y z, hs_rescale (Links K) e o c K x y z ↔ K x y z) ↔ c=e) ∧
        ((∀ x y z, hs_scale_table (Links K) e o c K x y z ↔ K x y z) ↔ c=e)) ∧
      (∃ d, am_mul (Links K) e o d d e ∧ ¬ SameRow (Links K) d e) ∧
      (∀ S : X → Prop, Batch S → (∃ x, S x) →
        Batch (Growth.Step K S) ∧
        (∀ x y z, S x → S y → S z →
          (Growth.Seen K (Growth.Step K S) x y z ↔ Growth.Seen K S x y z)) ∧
        ∃ x y, S x ∧ Growth.Seen K (Growth.Step K S) x x y ∧
          ∀ w, S w → ¬ SameRow (Links K) y w) ∧
      ¬ Concise.ContactInput.datum (Links K) ∧
      ¬ hs_rectangle (Links K) e ∧ ¬ hs_point_return K ∧
      (∀ x y z, ¬ hs_rebuild K x y z) ∧
      (¬ ∃ i U V, rax_solution (Links K) i U V) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop),
        Bridge (Links K) R F → ¬ ∃ i U V, rax_solution R i U V := by
  obtain ⟨X,K,e,f,o,r,grow,run,bound,heat,fail,single,no⟩ := hs_heat_real_gap
  exact ⟨X,K,e,f,o,r,grow,run,bound,heat,fail,single,hs_exact_admission_failure r no⟩

/-- Even with ordered products and the sharp decay threshold, the
    response at the unit can fail. A different presentation cannot
    change this failure into a solution on the same contacts. -/
theorem hs_exact_skew_separation :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Expands K K ∧ History.Continues K e f o ∧ joint_bound K e f o ∧
      (∃ d, ordered_products r.spine d) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      WholeComparison K ∧
      (∀ c, ((∀ x y z, hs_rescale (Links K) e o c K x y z ↔ K x y z) ↔ c=e) ∧
        ((∀ x y z, hs_scale_table (Links K) e o c K x y z ↔ K x y z) ↔ c=e)) ∧
      (∃ d, am_mul (Links K) e o d d e ∧ ¬ SameRow (Links K) d e) ∧
      (∀ S : X → Prop, Batch S → (∃ x, S x) →
        Batch (Growth.Step K S) ∧
        (∀ x y z, S x → S y → S z →
          (Growth.Seen K (Growth.Step K S) x y z ↔ Growth.Seen K S x y z)) ∧
        ∃ x y, S x ∧ Growth.Seen K (Growth.Step K S) x x y ∧
          ∀ w, S w → ¬ SameRow (Links K) y w) ∧
      ¬ Concise.ContactInput.datum (Links K) ∧
      ¬ hs_rectangle (Links K) e ∧ ¬ hs_point_return K ∧
      (∀ x y z, ¬ hs_rebuild K x y z) ∧
      (¬ ∃ i U V, rax_solution (Links K) i U V) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop),
        Bridge (Links K) R F → ¬ ∃ i U V, rax_solution R i U V := by
  obtain ⟨X,K,e,f,o,r,grow,run,bound,prod,dec,all,fail,single,no⟩ := hs_heat_skew_gap
  exact ⟨X,K,e,f,o,r,grow,run,bound,prod,dec,all,fail,single,hs_exact_admission_failure r no⟩

/-- The positive cases need not be equivalent even when both satisfy
    the original named condition on each face. The cube question
    separates the carriers by an internally expressible proposition. -/
theorem hs_exact_incomparable :
    ∃ (X Y : Type) (K : X → X → X → Prop) (U : Y → Y → Y → Prop)
      (e o : X) (i k : Y),
      WholeComparison K ∧ WholeComparison U ∧
      Concise.ContactInput.datum (Links K) ∧ Concise.ContactInput.datum (Links (hs_dual K)) ∧
      Concise.ContactInput.datum (Links U) ∧ Concise.ContactInput.datum (Links (hs_dual U)) ∧
      rax_solution (Links K) e K (hs_dual K) ∧ rax_solution (Links U) i U (hs_dual U) ∧
      ¬ tx_root (Links K) e o ∧ tx_root (Links U) i k ∧
      ∀ Q R, (Q=Links K ∨ Q=Links (hs_dual K)) → (R=Links U ∨ R=Links (hs_dual U)) →
        ¬ ∃ G, Bridge Q R G := by
  obtain ⟨X,Y,K,U,e,_,o,_,i,_,k,_,⟨a,p⟩,⟨b,q⟩,r,t,_,_,miss,hit,diff⟩ := hs_path_models
  have s := (hs_path_pair r).mp p
  have v := (hs_path_pair t).mp q
  have left : DistinctAxis (Links K) e := fun {_ _} rx yx => r.spine.axis rx yx
  have right : DistinctAxis (Links U) i := fun {_ _} rx yx => t.spine.axis rx yx
  exact ⟨X,Y,K,U,e,o,i,k,a,b,(hs_exact_admission r).mpr s,
    (hs_exact_decode s left (Links (hs_dual K)) (.inr (fun _ _ => Iff.rfl))).2.2,
    (hs_exact_admission t).mpr v,
    (hs_exact_decode v right (Links (hs_dual U)) (.inr (fun _ _ => Iff.rfl))).2.2,
    s,v,miss,hit,diff⟩

#print axioms hs_exact_restore_mark
#print axioms hs_exact_admission
#print axioms hs_exact_admission_rows
#print axioms hs_exact_admission_bridge
#print axioms hs_exact_admission_point
#print axioms hs_exact_admission_rectangle
#print axioms hs_exact_admission_cell
#print axioms hs_exact_admission_nonempty
#print axioms hs_exact_admission_pairs
#print axioms hs_exact_admission_scale
#print axioms hs_exact_admission_failure
#print axioms hs_exact_real_separation
#print axioms hs_exact_skew_separation
#print axioms hs_exact_incomparable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
