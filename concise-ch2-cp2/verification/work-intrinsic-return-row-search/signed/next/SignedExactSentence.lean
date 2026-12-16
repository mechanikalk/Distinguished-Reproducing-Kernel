import SignedExactReport
import SignedPointReport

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

variable {X : Type} {Q : X → X → Prop} {e f o : X} {K L : X → X → X → Prop}

/-- No decision, witness or double negation of Z is required. Alignment
    descends to every restriction. The two points separated by a full
    return therefore cannot both come from the old reference line. -/
theorem hs_exact_slice_truth (h : hs_exact_exchange Q e o) (Z : Prop) :
    Concise.ContactInput.datum (hs_exact_slice Q e Z) ↔ Z := by
  constructor
  · intro d
    obtain ⟨a,b,ab⟩ := hs_exact_exchange_datum.mp d
    obtain ⟨c,miss⟩ := (hs_exact_local_iff.mp ab).2
    rcases a.property with ea|z
    · rcases c.property with ec|z
      · obtain ⟨sym,zero,_,⟨p,off⟩,turn,root,swap,G,g,oe⟩ := hs_exact_exchange_parts.mp h
        have joint := (hs_exact_exchange_joint zero root swap).2
        have s : hs_focus Q e o :=
          ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single joint) al,turn,G,e,p,g,oe,off⟩
        have ac := hs_focus_join s (hs_focus_live s) (total_aligned_flip ea) ec
        apply False.elim
        apply miss
        apply rw_line.mp
        rcases rw_line.mpr ac with same|apart
        · exact .inl (fun t => same t.val)
        exact .inr (fun ⟨t,l,r⟩ => apart ⟨t.val,l,r⟩)
      exact z
    exact z
  intro z
  exact (hs_exact_slice_iff h (fun no => no z)).mpr z

/-- The shorter test on the same carrier has exactly double-negated
    strength, even if it chooses a different reference and blank. -/
theorem hs_exact_slice_possible (h : hs_exact_exchange Q e o) (Z : Prop) :
    (∃ a b, hs_exact_local (hs_exact_slice Q e Z) a b) ↔ ¬ ¬ Z := by
  constructor
  · rintro ⟨a,b,test⟩ no
    exact hs_exact_local_possible test (fun full =>
      no ((hs_exact_slice_truth h Z).mp (hs_exact_exchange_datum.mpr ⟨a,b,full⟩)))
  intro nn
  obtain ⟨a,b,test,_,_⟩ := hs_exact_slice_local h nn
  exact ⟨a,b,test⟩

/-- The inclusion of two retained carriers is exactly implication.
    No Boolean value for either proposition is required. -/
theorem hs_exact_slice_inclusion (h : hs_exact_exchange Q e o) (A B : Prop) :
    (∀ x, (Aligned Q e x ∨ A) → (Aligned Q e x ∨ B)) ↔ (A → B) := by
  obtain ⟨p,off⟩ := (hs_exact_local_iff.mp h).2
  exact ⟨fun carry a => (carry p (.inr a)).resolve_left off,
    fun imp _ => Or.imp id imp⟩

/-- The two faces can also read an implication by comparing all
    readings of the conjunction with those of its first factor. -/
theorem hs_exact_profile_arrow (s : rax_solution Q e K L) (A B : Prop) :
    (∀ x, ReadsBit K (A ∧ B) x ↔ ReadsBit L A x) ↔ (A → B) := by
  apply (hs_exact_profile s (A ∧ B) A).symm.trans
  exact ⟨fun same a => (same.mpr a).2,fun imp => ⟨And.left,fun a => ⟨a,imp a⟩⟩⟩

/-- When two truth points exist, multiplication tests the same order.
    The inputs may be read on opposite faces. -/
theorem hs_exact_product_arrow (s : rax_solution Q e K L) (pin : DistinctAxis Q e)
    (z : Origin Q o) (A B : Prop) (x y : X) (a : ReadsBit K A x) (b : ReadsBit L B y) :
    am_mul Q e o x y x ↔ (A → B) := by
  obtain ⟨p,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have op := pin (rw_exact pin (am_null w)) ((am_is_zero w).mp z)
  subst p
  obtain ⟨zero,one⟩ := hs_exact_bit_names w pin s k l (F := K) (.inl rfl)
  have b' := (rbit_agree (rax_solution_iff.mp s)).mpr b
  apply ((hs_exact_bit_operations w pin zero one).2 A B x y a b' x).2.1.trans
  exact ⟨fun read t => (read.2.mpr (a.2.mp t)).2,
    fun imp => ⟨a.1,fun t => a.2.mp t.1,fun u => ⟨a.2.mpr u,imp (a.2.mpr u)⟩⟩⟩

/-- An initial record on K needs only whole comparison and the
    reflected column test. It contains neither the named datum nor a
    verification law. The same K and its computed partner record the
    complete conclusion, including the rule for reading that conclusion. -/
theorem hs_exact_sentence :
    pure_record K (WholeComparison K ∧ hs_point_return K) ↔
    ∃ e f o,
      let L := hs_dual K
      let Q := Links K
      let recovered : Prop :=
        ReturnsAt K e f o ∧ Concise.ContactInput.datum Q ∧
        rax_solution Q e K L ∧
        (∃ (Y : Type) (R : Y → Y → Prop), Concise.ContactInput.datum R) ∧
        (∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
          Concise.ContactInput.datum R ∧
          ∀ U V, Concise.ContactInput.observe R e U V ↔
            (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
        (∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z)) ∧
        (∀ Z, (Concise.ContactInput.datum (hs_exact_slice Q e Z) ↔ Z) ∧
          ((∃ a b, hs_exact_local (hs_exact_slice Q e Z) a b) ↔ ¬ ¬ Z)) ∧
        ∀ A B : Prop,
          ((∀ x, (Aligned Q e x ∨ A) → (Aligned Q e x ∨ B)) ↔ (A → B)) ∧
          ((∀ x, ReadsBit K (A ∧ B) x ↔ ReadsBit L A x) ↔ (A → B)) ∧
          ∀ x y, ReadsBit K A x → ReadsBit L B y → (am_mul Q e o x y x ↔ (A → B))
      pure_record K (pure_record L recovered) ∧
      ∀ T, pure_chain K L recovered T → VerifiedBit K T ∧ VerifiedBit L T := by
  constructor
  · intro seed
    obtain ⟨whole,point⟩ := pure_record_read seed
    obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
    have datum := (hs_exact_admission_point whole).mpr point
    have sol := (hs_exact_admission r).mp datum
    have pin : DistinctAxis (Links K) e := fun {_ _} rx yx => r.spine.axis rx yx
    have scan := hs_exact_scan_build (hs_exact_rows_identity.mp datum).1 r.spine.unit pin r.spine.origin
    have full := hs_exact_exchange_iff.mpr ⟨scan,r.spine.unit⟩
    have write (Z : Prop) (p : Z) :
        pure_record K (pure_record (hs_dual K) Z) ∧
        ∀ T, pure_chain K (hs_dual K) Z T → VerifiedBit K T ∧ VerifiedBit (hs_dual K) T :=
      ⟨(au_both (rax_solution_iff.mp sol)).mpr p,
        hs_exact_register Z p X (Links K) e K (hs_dual K) sol⟩
    refine ⟨e,f,o,write _ ?_⟩
    exact ⟨r,datum,sol,⟨X,Links K,datum⟩,
      fun R side => ⟨(hs_exact_decode sol pin R side).2.2,hs_exact_repeat sol R side⟩,
      hs_exact_readback sol,
      fun Z => ⟨hs_exact_slice_truth full Z,hs_exact_slice_possible full Z⟩,
      fun A B => ⟨hs_exact_slice_inclusion full A B,hs_exact_profile_arrow sol A B,
        hs_exact_product_arrow sol pin r.spine.origin A B⟩⟩
  rintro ⟨e,f,o,record,_⟩
  obtain ⟨r,datum,sol,_⟩ := pure_record_read (pure_record_read record)
  have whole := datum_full r.datum
  exact pure_record_write (au_ready (rax_solution_iff.mp sol)).1
    ⟨whole,(hs_exact_admission_point whole).mp datum⟩

/-- The same action S(z,b,a) says that (1+z)^3 times b is a.
    Read it forward at input one, or backward at output one and
    opposite pairing. Only the table extends a failed inverse by zero.
    This works on the original rows, before choosing scalar names. -/
theorem hs_exact_scale_relation (s : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧
      let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ z b a, S z b a ↔ ∃ c, S z e c ∧ am_mul Q e o c b a) ∧
      (∀ x y a, K x y a ↔ ∃ z, ap_value Q e o x y z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, ap_value Q e o x y z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o))) ∧
      ∀ z, Aligned Q e z → ((¬ ∃ b, S z b e) ↔ IntrinsicSum Q e z o) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨o,ra_origin w,?_⟩
  intro S
  have axis {z c} (p : ac_shift Q e o z c) : Aligned Q e c := by
    obtain ⟨_,_,_,sq,cube⟩ := p
    exact am_closed w cube (am_closed w sq (ad_axis w sq))
  have unit (z a) : S z e a ↔ ac_shift Q e o z a := by
    constructor
    · rintro ⟨c,p,m⟩
      exact hs_shift_move w p am_refl
        (am_congr w (am_one_right w (axis p)) m am_refl am_refl)
    exact fun p => ⟨a,p,am_one_right w (axis p)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z b a
    exact ⟨fun ⟨c,p,m⟩ => ⟨c,(unit z c).mpr p,m⟩,
      fun ⟨c,p,m⟩ => ⟨c,(unit z c).mp p,m⟩⟩
  · intro x y a
    apply (k x y a).trans
    exact ⟨fun ⟨z,h,p⟩ => ⟨z,h,(unit z a).mpr p⟩,
      fun ⟨z,h,p⟩ => ⟨z,h,(unit z a).mp p⟩⟩
  · intro x y b
    apply (l x y b).trans
    constructor
    · rintro ⟨z,t,c,h,neg,p,⟨co,bo⟩|m⟩
      · exact ⟨z,t,h,neg,.inr ⟨(unit t o).mpr (hs_shift_move w p am_refl co),bo⟩⟩
      exact ⟨z,t,h,neg,.inl ⟨c,p,m⟩⟩
    rintro ⟨z,t,h,neg,⟨c,p,m⟩|⟨p,bo⟩⟩
    · exact ⟨z,t,c,h,neg,p,.inr m⟩
    exact ⟨z,t,o,h,neg,(unit t o).mp p,.inl ⟨am_refl,bo⟩⟩
  intro z rz
  constructor
  · intro no
    obtain ⟨c,p,rc⟩ := ac_shift_total w rz
    obtain ⟨b,⟨co,_⟩|m⟩ := ac_recip_total w rc
    · exact (ac_shift_zero w p).mp co
    exact (no ⟨b,c,p,m⟩).elim
  rintro neg ⟨b,c,p,m⟩
  exact am_one_live w ((am_zero w m).mpr (.inl ((ac_shift_zero w p).mpr neg)))

/-- Start one step down, with a selected pair and its scalar names.
    Choose any observing pair, then read contacts and the NEXT unit
    from either output. A step does not test the datum, equality with
    the previous unit, or equality with either of the starting tables. -/
theorem hs_exact_restart (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    let step (R : X → X → Prop) (i : X) (S : X → X → Prop) (j : X) :=
      ∃ U V, Concise.ContactInput.observe R i U V ∧
        ((Equivalent S (Links U) ∧ ∃ a, ConstantRow U a j) ∨
         (Equivalent S (Links V) ∧ ∃ a, ConstantRow V a j))
    let reach (R : X → X → Prop) (i : X) (S : X → X → Prop) (j : X) :=
      ∀ C : (X → X → Prop) → X → Prop,
        C R i → (∀ A a B b, C A a → step A a B b → C B b) → C S j
    Concise.ContactInput.datum Q ∧
    (∀ R i, reach Q e R i ↔ i = e ∧ (Equivalent R (Links K) ∨ Equivalent R (Links L))) ∧
    ∀ R i, reach Q e R i →
      Concise.ContactInput.datum R ∧ rax_solution R i K L ∧ DistinctAxis R i ∧
      step R i Q e ∧
      (∀ S j, (reach R i S j ↔ reach Q e S j) ∧ (reach Q e S j ↔ step R i S j)) ∧
      ∀ U V, Concise.ContactInput.observe R i U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z) := by
  intro step reach
  let side (R : X → X → Prop) (i : X) :=
    i = e ∧ (Equivalent R (Links K) ∨ Equivalent R (Links L))
  have start : side Q e := ⟨rfl,(hs_input_faces s).mp s⟩
  obtain ⟨uk,ul⟩ := hs_exact_units s pin
  have advance (R i S j) (r : side R i) : step R i S j ↔ side S j := by
    obtain ⟨ie,face⟩ := r
    subst i
    constructor
    · rintro ⟨U,V,obs,nextFace⟩
      obtain ⟨left,right⟩ := (hs_exact_repeat s R face U V).mp obs
      rcases nextFace with ⟨a,t,row⟩|⟨b,t,row⟩
      · exact ⟨(uk j).mp ⟨t,fun y => (left t y j).mp (row y)⟩,
          .inl (fun x y => (a x y).trans (au_links left x y))⟩
      exact ⟨(ul j).mp ⟨t,fun y => (right t y j).mp (row y)⟩,
        .inr (fun x y => (b x y).trans (au_links right x y))⟩
    rintro ⟨je,sideS⟩
    refine ⟨K,L,(hs_exact_repeat s R face K L).mpr
      ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,?_⟩
    exact sideS.elim (fun a => .inl ⟨a,(uk j).mpr je⟩) (fun b => .inr ⟨b,(ul j).mpr je⟩)
  have orbit (R i S j) (r : side R i) : reach R i S j ↔ side S j :=
    ⟨fun path => path side r (fun A a B b c ab => (advance A a B b c).mp ab),
      fun d C base extend => extend R i S j base ((advance R i S j r).mpr d)⟩
  refine ⟨hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩,fun R i => orbit Q e R i start,?_⟩
  intro R i path
  obtain ⟨ie,face⟩ := (orbit Q e R i start).mp path
  subst i
  have r : side R e := ⟨rfl,face⟩
  obtain ⟨sol,axis,datum⟩ := hs_exact_decode s pin R face
  exact ⟨datum,sol,axis,(advance R e Q e r).mpr start,fun S j =>
    ⟨(orbit R e S j r).trans (orbit Q e S j start).symm,
      (orbit Q e S j start).trans (advance R e S j r).symm⟩,
    hs_exact_repeat s R face⟩

/-- The other entry point comes directly from the constructed geometry.
    Read its record, then use the actual polar rows to distinguish names. -/
theorem hs_exact_geometry_entry :
    ∃ (Y : Type) (R : Y → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      rax_solution R i U V ∧ DistinctAxis R i := by
  obtain ⟨_,_,U,V,_,record,_⟩ := hs_constructed_record
  have g := pure_record_read (pure_record_read record)
  exact ⟨ClaudeModel.Pt FieldModel.Euclid.Complex,ClaudeModel.Q,ClaudeModel.pe,
    U,V,g.2.1,fun {_ _} _ row => ClaudeModel.row_inj row⟩

/-- Every stage of the one-table condition regenerates the entire
    class, on both faces. Even the solution comes from that stage. -/
theorem hs_exact_any_stage (T : Prop)
    (path : pure_chain K (hs_dual K) (WholeComparison K ∧ hs_point_return K) T) :
    let A := WholeComparison K ∧ hs_point_return K
    let L := hs_dual K
    (T ↔ A) ∧ (VerifiedBit K T ↔ T) ∧ (VerifiedBit L T ↔ T) ∧
    (T ↔ Concise.ContactInput.datum (Links K) ∧
      ∀ U, pure_chain K L A U → U ∧ VerifiedBit K U ∧ VerifiedBit L U) := by
  intro A L
  have all (a : A) : Concise.ContactInput.datum (Links K) ∧
      ∀ U, pure_chain K L A U → U ∧ VerifiedBit K U ∧ VerifiedBit L U := by
    obtain ⟨i,_,_,r⟩ := comparison_one.mp a.1
    have d := (hs_exact_admission_point a.1).mpr a.2
    have sol := (hs_exact_admission r).mp d
    exact ⟨d,fun U c => ⟨(au_chain_iff (rax_solution_iff.mp sol) c).mpr a,
      hs_exact_register A a X (Links K) i K L sol U c⟩⟩
  have back := pure_chain_read path
  have read {F : X → X → X → Prop} : VerifiedBit F T → T :=
    fun ⟨_,bit,unit⟩ => bit.2.mpr unit
  exact ⟨⟨back,fun a => ((all a).2 T path).1⟩,
    ⟨read,fun t => ((all (back t)).2 T path).2.1⟩,
    ⟨read,fun t => ((all (back t)).2 T path).2.2⟩,
    ⟨fun t => all (back t),fun h => (h.2 T path).1⟩⟩

/-- A single table supplies the initial record, with no assumed
    carrier, field, truth assignment, geometric solution or proof law. -/
theorem hs_exact_sentence_model :
    ∃ (Y : Type) (U : Y → Y → Y → Prop),
      pure_record U (WholeComparison U ∧ hs_point_return U) := by
  obtain ⟨_,_,i,A,B,s,pin⟩ := hs_exact_geometry_entry
  have input := hs_exact_criterion.mpr ⟨i,A,B,s,pin⟩
  obtain ⟨_,_,_,Y,U,_,_,_,_,_,_,_,_,_,_,_,whole,point,_,_,r⟩ := hs_exact_separate input
  have sol := (hs_path_pair r).mp ((hs_point_paths r).mp point)
  exact ⟨Y,U,pure_record_write (au_ready (rax_solution_iff.mp sol)).1 ⟨whole,point⟩⟩

/-- Entrywise uniqueness and renewed observations by themselves
    can leave two scalar names indistinguishable. This example fails
    the named datum even though both faces reproduce the same pair. -/
theorem hs_exact_restart_limit :
    ∃ (Y : Type) (R : Y → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      rax_solution R i U V ∧ ¬ Concise.ContactInput.datum R ∧ ¬ DistinctAxis R i ∧
      ∀ S, (Equivalent S (Links U) ∨ Equivalent S (Links V)) →
        ∀ A B, Concise.ContactInput.observe S i A B ↔
          (∀ x y z, A x y z ↔ U x y z) ∧ (∀ x y z, B x y z ↔ V x y z) := by
  obtain ⟨Y,R,i,U,V,p,_,_,reject⟩ := au_alias
  have sol := rax_solution_iff.mpr p
  have no : ¬ Concise.ContactInput.datum R := by
    intro d
    obtain ⟨j,W,t⟩ := sgl_solution.mp d
    exact reject j W _ t
  exact ⟨Y,R,i,U,V,sol,no,fun axis => no (hs_exact_criterion.mpr ⟨i,U,V,sol,axis⟩),
    hs_exact_repeat sol⟩

#print axioms hs_exact_scale_relation
#print axioms hs_exact_restart_limit
#print axioms hs_exact_slice_truth
#print axioms hs_exact_slice_possible
#print axioms hs_exact_slice_inclusion
#print axioms hs_exact_profile_arrow
#print axioms hs_exact_product_arrow
#print axioms hs_exact_sentence
#print axioms hs_exact_restart
#print axioms hs_exact_geometry_entry
#print axioms hs_exact_any_stage
#print axioms hs_exact_sentence_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
