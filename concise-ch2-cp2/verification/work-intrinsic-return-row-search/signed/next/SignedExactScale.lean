import SignedExactSentence
import SignedReciprocal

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

variable {X : Type} {Q M D P : X → X → Prop} {e f o : X} {K L : X → X → X → Prop}

/-- At zero displacement the scale relation recovers exactly the old
    comparisons. Pinning a scalar name is equivalent to recovering
    that input point, on the whole axis, in this single experiment. -/
theorem hs_exact_scale_zero (w : rw_marked Q e o f M D P) :
    let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
    (∀ b a, S o b a ↔ SameRow Q a b) ∧
    (DistinctAxis Q e ↔ ∀ b a, Aligned Q e b → (S o b a ↔ a = b)) := by
  intro S
  have one : ac_shift Q e o o e :=
    ⟨e,e,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2,am_one_left,am_one_left⟩
  have same (b a) : S o b a ↔ SameRow Q a b := by
    constructor
    · rintro ⟨c,h,m⟩
      exact am_congr w m am_one_left (ac_shift_unique w h one am_refl) am_refl
    exact fun r => ⟨e,one,hs_exact_name (am_rev r)⟩
  refine ⟨same,?_⟩
  constructor
  · intro pin b a rb
    refine (same b a).trans ⟨pin (rw_exact pin rb),?_⟩
    rintro rfl
    exact am_refl
  intro test b a rb ab
  exact (test b a (rw_align rb)).mp ((same b a).mpr ab)

/-- A coefficient can have several names. Reading the scale backward
    is unambiguous precisely when the coefficient is nonzero and
    scalar inputs have distinct names. No cancellation premise. -/
theorem hs_exact_scale_back (w : rw_marked Q e o f M D P) {C : X → Prop}
    (cell : ∃ c, Aligned Q e c ∧ ∀ t, C t ↔ SameRow Q t c) :
    let A (x a : X) := ∃ c, C c ∧ am_mul Q e o c x a
    (∀ x y a, Aligned Q e x → A x a → A y a → y = x) ↔
      DistinctAxis Q e ∧ ¬ C o := by
  intro A
  obtain ⟨c,rc,row⟩ := cell
  have atC (x a) : A x a ↔ am_mul Q e o c x a := by
    constructor
    · rintro ⟨d,hd,m⟩
      exact am_move w m ((row d).mp hd) am_refl am_refl
    exact fun m => ⟨c,(row c).mpr am_refl,m⟩
  constructor
  · intro back
    constructor
    · intro x y rx yx
      obtain ⟨a,m,_⟩ := am_total w rc x
      exact back x y a (rw_align rx) ((atC x a).mpr m)
        ((atC y a).mpr (am_move w m am_refl (am_rev yx) am_refl))
    intro co
    have eq := back e o o am_unit ⟨o,co,am_zero_left⟩ ⟨o,co,am_zero_left⟩
    subst o
    exact am_one_live w am_refl
  rintro ⟨pin,live⟩ x y a rx p q
  have nz : ¬ SameRow Q c o := fun co => live ((row o).mpr (am_rev co))
  exact pin (rw_exact pin rx)
    ((am_cancel w nz ((atC y a).mp q) ((atC x a).mp p)).mpr am_refl)

/-- The compact unit column determines the action on every input.
    The domain of the shifted cube itself recovers the scalar line. -/
theorem hs_exact_scale_column (s : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧
      (∀ z c, ac_shift Q e o z c ↔ Aligned Q e z ∧ K z e c) ∧
      ∀ z b a, (∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a) ↔
        Aligned Q e z ∧ ∃ c, K z e c ∧ am_mul Q e o c b a := by
  obtain ⟨o,_,_,_,_,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have col (z c) : ac_shift Q e o z c ↔ Aligned Q e z ∧ K z e c := by
    constructor
    · intro p
      obtain ⟨u,v,add,sq,cube⟩ := p
      have rz := az_diff_axis w am_unit (ad_axis w sq) add
      exact ⟨rz,(k z e c).mpr ⟨z,ap_scalar w rz,u,v,add,sq,cube⟩⟩
    rintro ⟨rz,hit⟩
    obtain ⟨_,v,p⟩ := (k z e c).mp hit
    exact hs_shift_move w p (ap_unique w v (ap_scalar w rz)) am_refl
  refine ⟨o,ra_origin w,col,?_⟩
  intro z b a
  constructor
  · rintro ⟨c,p,m⟩
    obtain ⟨rz,hit⟩ := (col z c).mp p
    exact ⟨rz,c,hit,m⟩
  rintro ⟨rz,c,hit,m⟩
  exact ⟨c,(col z c).mpr ⟨rz,hit⟩,m⟩

/-- At a specified scalar displacement, one backward reading per result
    is equivalent to both scalar distinction and the absence of a pole. -/
theorem hs_exact_scale_cancel (w : rw_marked Q e o f M D P) {z : X}
    (rz : Aligned Q e z) :
    let S (b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
    (∀ x y a, Aligned Q e x → S x a → S y a → y = x) ↔
      DistinctAxis Q e ∧ ¬ IntrinsicSum Q e z o := by
  obtain ⟨c,p,rc⟩ := ac_shift_total w rz
  have row (t) : ac_shift Q e o z t ↔ SameRow Q t c :=
    ⟨fun q => ac_shift_unique w q p am_refl,fun h => hs_shift_move w p am_refl (am_rev h)⟩
  apply (hs_exact_scale_back w (C := ac_shift Q e o z) ⟨c,rc,row⟩).trans
  have zero : ac_shift Q e o z o ↔ IntrinsicSum Q e z o :=
    ⟨fun h => (ac_shift_zero w h).mp am_refl,
     fun h => hs_shift_move w p am_refl ((ac_shift_zero w p).mpr h)⟩
  exact ⟨fun h => ⟨h.1,fun t => h.2 (zero.mpr t)⟩,fun h => ⟨h.1,fun t => h.2 (zero.mp t)⟩⟩

/-- One recoverable nonempty section suffices. Its displacement need
    not be supplied on the axis or certified regular. In return every
    regular section has a genuine inverse for every scalar output. -/
theorem hs_exact_scale_inverse (w : rw_marked Q e o f M D P) :
    let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
    let back (z : X) := ∀ x y a, Aligned Q e x → S z x a → S z y a → y = x
    (DistinctAxis Q e ↔ ∃ z, (∃ b a, S z b a) ∧ back z) ∧
    (DistinctAxis Q e → ∀ z, Aligned Q e z →
      ((¬ IntrinsicSum Q e z o) ↔
        ∀ a, Aligned Q e a → ∃ b, Aligned Q e b ∧ ∀ y, S z y a ↔ y = b)) := by
  intro S back
  have shift {z b a} (p : S z b a) : Aligned Q e z := by
    obtain ⟨_,⟨_,_,plus,sq,_⟩,_⟩ := p
    exact az_diff_axis w am_unit (ad_axis w sq) plus
  constructor
  · constructor
    · intro pin
      have id := (hs_exact_scale_zero w).2.mp pin
      refine ⟨o,⟨e,e,(id e e am_unit).mpr rfl⟩,?_⟩
      intro x y a rx p q
      have ax := (id x a rx).mp p
      subst a
      exact pin (rw_exact pin rx) (am_rev (((hs_exact_scale_zero w).1 y x).mp q))
    rintro ⟨z,⟨b,a,p⟩,inv⟩
    exact ((hs_exact_scale_cancel w (shift p)).mp inv).1
  intro pin z rz
  constructor
  · intro reg a ra
    obtain ⟨c,p,rc⟩ := ac_shift_total w rz
    have nc : ¬ SameRow Q c o := fun h => reg ((ac_shift_zero w p).mp h)
    obtain ⟨b,d,rb⟩ := hs_div_total w ra rc
    have m := aq_comm w ((hs_div_exact w rc nc).mp d) rc
    have hit : S z b a := ⟨c,p,m⟩
    have cancel := (hs_exact_scale_cancel w rz).mpr ⟨pin,reg⟩
    refine ⟨b,rb,fun y => ⟨cancel b y a rb hit,?_⟩⟩
    rintro rfl
    exact hit
  intro inv neg
  obtain ⟨b,_,eq⟩ := inv e am_unit
  obtain ⟨c,p,m⟩ := (eq b).mpr rfl
  exact am_one_live w ((am_zero w m).mpr (.inl ((ac_shift_zero w p).mpr neg)))

/-- A fixed table and any constant row give one consistent frame.
    This calculation permits either face. Every cell is an entire
    scalar row, even before names have been distinguished. -/
theorem hs_exact_scale_frame (d : Equivalent Q (Links K)) (unit : ConstantRow K o e)
    (fixed : ∀ x y z, hs_rebuild K x y z ↔ K x y z) :
    (∃ f M D P, rw_marked Q e o f M D P) ∧
    ∀ x y, ∃ c, Aligned Q e c ∧ ∀ t, K x y t ↔ SameRow Q t c := by
  have face := hs_rebuild_fixed.mpr ⟨⟨o,o,e,unit o⟩,fixed⟩
  have recover {p g : X} {H J T : X → X → Prop} (w : rw_marked Q e p g H J T)
      (ch : hs_channel Q e p (rmv Q e p) K)
      (all : ∀ x y, ∃ c, K x y c ∧ ∀ t, K x y t → SameRow Q t c) :
      (∃ f M D P, rw_marked Q e o f M D P) ∧
      ∀ x y, ∃ c, Aligned Q e c ∧ ∀ t, K x y t ↔ SameRow Q t c := by
    have op := ((hs_standard_marks w ch).mp unit).1
    refine ⟨⟨g,_,_,_,rw_across (dc_rows w.1) am_refl (am_rev op) am_refl w⟩,?_⟩
    intro x y
    obtain ⟨c,h,unique⟩ := all x y
    obtain ⟨rc,move⟩ := hs_standard_output w ch h
    exact ⟨c,rc,fun t => ⟨unique t,fun r => move t (am_rev r)⟩⟩
  rcases hs_face_at face ⟨o,unit⟩ with ⟨off,s⟩|⟨on,s⟩
  · have sol := (hs_input_faces s).mpr (.inl d)
    obtain ⟨_,_,_,_,_,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
    exact recover w ((hs_standard_direction w).mpr (.inl ⟨fun h => off ((d e e).mp h),k⟩))
      (fun x y => (rax_cells sol x y).1)
  have sol := (hs_input_faces s).mpr (.inr d)
  obtain ⟨_,_,_,_,_,w,_,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact recover w ((hs_standard_direction w).mpr (.inr ⟨(d e e).mpr on,l⟩))
    (fun x y => (rax_cells sol x y).2)

/-- Answer one unit-column query on the supplied face. Scale by
    its answer, then try to recover the input. This test contains
    neither a sign nor a power nor a scalar-separation clause. -/
theorem hs_exact_scale_test (d : Equivalent Q (Links K)) (unit : ConstantRow K o e)
    (fixed : ∀ x y z, hs_rebuild K x y z ↔ K x y z) :
    let A (z b a : X) := ∃ c, K z e c ∧ am_mul Q e o c b a
    let back (z : X) := ∀ x y a, Aligned Q e x → A z x a → A z y a → y = x
    (∀ z, back z ↔ DistinctAxis Q e ∧ ¬ K z e o) ∧
    ((∃ z, back z) ↔ ∀ b a, Aligned Q e b → (A o b a ↔ a = b)) ∧
    ((∃ z, back z) ↔ DistinctAxis Q e) := by
  intro A back
  obtain ⟨⟨_,_,_,_,w⟩,cells⟩ := hs_exact_scale_frame d unit fixed
  have each (z) : back z ↔ DistinctAxis Q e ∧ ¬ K z e o :=
    hs_exact_scale_back w (cells z e)
  obtain ⟨c,_,row⟩ := cells o e
  have ec := (row e).mp (unit e)
  have test : (∃ z, back z) ↔ DistinctAxis Q e :=
    ⟨fun ⟨z,h⟩ => ((each z).mp h).1,fun pin => ⟨o,(each o).mpr ⟨pin,
      fun h => am_one_live w (am_trans ec (am_rev ((row o).mp h)))⟩⟩⟩
  refine ⟨each,test.trans ?_,test⟩
  constructor
  · intro pin b a rb
    constructor
    · rintro ⟨t,hit,m⟩
      exact pin (rw_exact pin rb) (am_congr w m am_one_left
        (am_trans ((row t).mp hit) (am_rev ec)) am_refl)
    rintro rfl
    exact ⟨e,unit e,am_one_left⟩
  intro exactAtZero b a rb ab
  exact (exactAtZero b a (rw_align rb)).mp ⟨e,unit e,hs_exact_name (am_rev ab)⟩

/-- One table with the recovered unit must reproduce its entries.
    It suffices that one unit-column reading allows the source scalar
    to be recovered from its scaled result. -/
theorem hs_exact_scale_datum :
    Concise.ContactInput.datum Q ↔
    ∃ K o e, Equivalent Q (Links K) ∧ ConstantRow K o e ∧
      (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧
      ∃ z, ∀ x y a, Aligned Q e x →
        (∃ c, K z e c ∧ am_mul Q e o c x a) →
        (∃ c, K z e c ∧ am_mul Q e o c y a) → y = x := by
  apply hs_exact_fixed_table.trans
  constructor
  · rintro ⟨e,K,d,⟨o,unit⟩,fixed,names⟩
    have face := hs_rebuild_fixed.mpr ⟨⟨o,o,e,unit o⟩,fixed⟩
    have pin : DistinctAxis Q e := fun {_ _} r h => (hs_exact_row_names face d).mpr names r h
    exact ⟨K,o,e,d,unit,fixed,(hs_exact_scale_test d unit fixed).2.2.mpr pin⟩
  rintro ⟨K,o,e,d,unit,fixed,back⟩
  have face := hs_rebuild_fixed.mpr ⟨⟨o,o,e,unit o⟩,fixed⟩
  have pin : DistinctAxis Q e := fun {_ _} r h => (hs_exact_scale_test d unit fixed).2.2.mp back r h
  exact ⟨e,K,d,⟨o,unit⟩,fixed,(hs_exact_row_names face d).mp pin⟩

/-- Recover on this very carrier. The order is determined internally.
    The recorded statement includes the entire initial test, the datum,
    repeatability and the verification rule for further recordings. -/
theorem hs_exact_scale_record :
    let A := Equivalent Q (Links K) ∧ ConstantRow K o e ∧
      (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧
      ∃ z, ∀ x y a, Aligned Q e x →
        (∃ c, K z e c ∧ am_mul Q e o c x a) →
        (∃ c, K z e c ∧ am_mul Q e o c y a) → y = x
    A ↔ ∃ U V : X → X → X → Prop,
      ((U = K ∧ V = hs_mate K) ∨ (U = hs_mate K ∧ V = K)) ∧
      let recovered := A ∧ Concise.ContactInput.datum Q ∧ rax_solution Q e U V ∧
        (∀ R, (Equivalent R (Links U) ∨ Equivalent R (Links V)) →
          Concise.ContactInput.datum R ∧ DistinctAxis R e ∧
          ∀ H J, Concise.ContactInput.observe R e H J ↔
            (∀ x y z, H x y z ↔ U x y z) ∧ (∀ x y z, J x y z ↔ V x y z)) ∧
        (∀ Z T, pure_chain U V Z T → (VerifiedBit U T ↔ Z) ∧ (VerifiedBit V T ↔ Z)) ∧
        (∀ Z : Prop, Z → ∀ T, pure_chain U V Z T → VerifiedBit U T ∧ VerifiedBit V T)
      pure_record U (pure_record V recovered) ∧
      ∀ T, pure_chain U V recovered T → VerifiedBit U T ∧ VerifiedBit V T := by
  intro A
  constructor
  · intro a
    obtain ⟨d,unit,fixed,back⟩ := a
    have face := hs_rebuild_fixed.mpr ⟨⟨o,o,e,unit o⟩,fixed⟩
    have pin : DistinctAxis Q e := fun {_ _} r h => (hs_exact_scale_test d unit fixed).2.2.mp back r h
    have ordered : ∃ U V : X → X → X → Prop,
        ((U = K ∧ V = hs_mate K) ∨ (U = hs_mate K ∧ V = K)) ∧ rax_solution Q e U V := by
      rcases hs_face_at face ⟨o,unit⟩ with ⟨_,s⟩|⟨_,s⟩
      · exact ⟨K,hs_mate K,.inl ⟨rfl,rfl⟩,(hs_input_faces s).mpr (.inl d)⟩
      exact ⟨hs_mate K,K,.inr ⟨rfl,rfl⟩,(hs_input_faces s).mpr (.inr d)⟩
    obtain ⟨U,V,order,s⟩ := ordered
    have write (Z : Prop) (p : Z) :
        pure_record U (pure_record V Z) ∧
        ∀ T, pure_chain U V Z T → VerifiedBit U T ∧ VerifiedBit V T :=
      ⟨(au_both (rax_solution_iff.mp s)).mpr p,hs_exact_register Z p X Q e U V s⟩
    refine ⟨U,V,order,write _ ?_⟩
    exact ⟨⟨d,unit,fixed,back⟩,(hs_exact_restart s pin).1,s,
      fun R side => ⟨(hs_exact_decode s pin R side).2.2,(hs_exact_decode s pin R side).2.1,
        hs_exact_repeat s R side⟩,hs_exact_readback s,fun Z p => (write Z p).2⟩
  rintro ⟨_,_,_,record,_⟩
  exact (pure_record_read (pure_record_read record)).1

/-- Exhibit the single-table test without assuming a field, an initial
    datum or a solution. Start at the constructed geometric entry. -/
theorem hs_exact_scale_model :
    ∃ (Y : Type) (R : Y → Y → Prop) (F : Y → Y → Y → Prop) (p i : Y),
      Equivalent R (Links F) ∧ ConstantRow F p i ∧
      (∀ x y z, hs_rebuild F x y z ↔ F x y z) ∧
      ∃ z, ∀ x y a, Aligned R i x →
        (∃ c, F z i c ∧ am_mul R i p c x a) →
        (∃ c, F z i c ∧ am_mul R i p c y a) → y = x := by
  obtain ⟨Y,R,i,U,V,s,pin⟩ := hs_exact_geometry_entry
  exact ⟨Y,R,hs_exact_scale_datum.mp (hs_exact_criterion.mpr ⟨i,U,V,s,pin⟩)⟩

#print axioms hs_exact_scale_zero
#print axioms hs_exact_scale_back
#print axioms hs_exact_scale_column
#print axioms hs_exact_scale_cancel
#print axioms hs_exact_scale_inverse
#print axioms hs_exact_scale_frame
#print axioms hs_exact_scale_test
#print axioms hs_exact_scale_datum
#print axioms hs_exact_scale_record
#print axioms hs_exact_scale_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
