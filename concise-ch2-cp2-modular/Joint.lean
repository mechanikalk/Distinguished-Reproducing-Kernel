import Reconstruction
import Recording

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q : X → X → Prop} {e : X} {K L : X → X → X → Prop}

/-- Arithmetic and both measures use the very origin and unit that
    determine the observed tables. The solution, scalar separation
    and original input are absent from the recorded conjunction. -/
def hs_shared (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  (Equivalent Q (Links K) ∨ Equivalent Q (Links L)) ∧
  (∀ x y z, hs_rebuild K x y z ↔ K x y z) ∧
  (∀ x y z, hs_rebuild L x y z ↔ L x y z) ∧
  (∀ i, (∃ j, ConstantRow K j i) ↔ i = e) ∧
  (∀ i, (∃ j, ConstantRow L j i) ↔ i = e) ∧
  ∃ o f b c, Origin Q o ∧ IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
    (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
    (∀ x y, Aligned Q e x → Aligned Q e y →
      (∃ a, Aligned Q e a ∧ ∀ z, IntrinsicSum Q x y z ↔ z = a) ∧
      (∃ b, Aligned Q e b ∧ ∀ z, IntrinsicSum Q y z x ↔ z = b) ∧
      (∃ c, Aligned Q e c ∧ ∀ z, am_mul Q e o x y z ↔ z = c) ∧
      (∃ d, Aligned Q e d ∧ am_star Q e o d x ∧ ∀ z, am_star Q e o x z ↔ z = d) ∧
      ∀ n, rc_count Q e o n → ∃ t, Aligned Q e t ∧ ∀ z, rpow_at Q e o x n z ↔ z = t) ∧
    (∀ F, (F = K ∨ F = L) → ∀ (Z W : Prop) (x y : X),
      ReadsBit F Z x → ReadsBit F W y → ∀ z,
        (IntrinsicSum Q x z e ↔ ReadsBit F (¬ Z) z) ∧
        (am_mul Q e o x y z ↔ ReadsBit F (Z ∧ W) z) ∧
        ((∃ a b, IntrinsicSum Q x a e ∧ am_mul Q e o a y b ∧ IntrinsicSum Q x b z) ↔
          ReadsBit F (Z ∨ W) z)) ∧
    (∀ x y, ∃ q t, hs_read Q e o true e x e y q t) ∧
    (¬ ∃ q t, hp_line Q e o false e e o f e e o f q t) ∧
    (∃ q t, hp_line Q e o true e e o f e e o f q t) ∧
    (∀ sign a b, Aligned Q e a → Aligned Q e b → ∀ x y,
      ((¬ hs_pair Q e o sign a x a x o) ∧ (¬ hs_pair Q e o sign b y b y o)) ↔
        ∃ q t, (∀ i j, hs_read Q e o sign a x b y i j ↔ i = q ∧ j = t) ∧
          IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
          (t = o ↔ hs_pair Q e o sign a x b y o) ∧
          (q = e ↔ hs_pair Q e o sign a x b y o)) ∧
    (∀ sign a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
      ∀ x y u v,
      ((¬ hp_exterior Q e o sign a x b y a x b y o) ∧
        (¬ hp_exterior Q e o sign c u d v c u d v o)) ↔
        ∃ q t, (∀ i j, hp_line Q e o sign a x b y c u d v i j ↔ i = q ∧ j = t) ∧
          IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t) ∧
    (∀ Z T, pure_chain K L Z T → (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z)) ∧
    ∀ R, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
      Origin R o ∧
      (∀ U V, Concise.ContactInput.observe R e U V ↔
        (∀ x y z, U x y z ↔ K x y z) ∧ (∀ x y z, V x y z ↔ L x y z)) ∧
      (∀ u v i j, Concise.ContactInput.observe R e
        (hs_rescale R e o u (rgc_eval R e o i)) (hs_rescale R e o v (rgc_partner R e o j)) ↔
        u = e ∧ v = e ∧ i = c ∧ j = c) ∧
      (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
      (∀ x y z, am_mul Q e o x y z ↔ am_mul R e o x y z) ∧
      (∀ a, (Aligned R e a ∧ a ≠ o) ↔
        ∃ d, Aligned R e d ∧ d ≠ o ∧
          (∀ t, am_mul R e o a t e ↔ t = d) ∧ (∀ t, am_mul R e o t a e ↔ t = d)) ∧
      (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R e o sign a x b y q t) ∧
      ∀ sign a x b y c u d v q t,
        hp_line Q e o sign a x b y c u d v q t ↔ hp_line R e o sign a x b y c u d v q t

theorem hs_at_pair (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    hs_shared Q e K L := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨one,two⟩ := hs_exact_units s pin
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  obtain ⟨_,_,_,miss,hit⟩ := hp_boundary_line w
  obtain ⟨faceK,faceL⟩ := hs_face_of s
  refine ⟨(hs_input_faces s).mp s,hs_rebuild_kept faceK,hs_rebuild_kept faceL,
    one,two,o,f,b,c,ra_origin w,ee,be,k,l,
    fun _ _ => hs_exact_scalar_graphs w pin,?_,hs_affine_compact w,miss,hit,
    fun sign _ _ => hs_exact_point_test w pin sign,
    fun sign _ _ _ _ => hs_exact_line_test w pin sign,hs_exact_readback s,?_⟩
  · intro F face
    obtain ⟨zero,unit⟩ := hs_exact_bit_names w pin s k l face
    exact (hs_exact_bit_operations w pin zero unit).2
  intro R side
  obtain ⟨sr,pr,_⟩ := hs_exact_decode s pin R side
  obtain ⟨⟨_,r⟩,add,mul⟩ := hs_exact_frame_return w k l side
  obtain ⟨_,origin,_,point,line⟩ := hs_exact_metric_return w pin k l sr
  exact ⟨origin,hs_exact_repeat s R side,
    hs_exact_four_parameters r pr ((add e e b).mp ee) ((add b e c).mp be),
    add,mul,hs_exact_axis_inverse r pr,point,line⟩

/-- One reconstructed entry supplies a marked frame. Single-valued
    multiplication by the unit distinguishes its scalar names. The
    coherence inside hs_rebuild then identifies the mark with e. -/
theorem hs_shared_entry {A : X → X → X → Prop} {a : X}
    (d : Equivalent Q (Links A)) (u : ConstantRow A a e)
    (hit : hs_rebuild A a a e)
    (one : ∀ H J, pmv_pair Q H J → H e e → ∀ x y, Radial Q e x → H x y → y=x) :
    rw_at Q e ∧ DistinctAxis Q e := by
  have pin : DistinctAxis Q e := by
    intro x y rx yx
    exact one _ _ (hs_exact_saturate (hs_exact_id Q)) ⟨e,rfl,am_refl⟩ x y rx ⟨x,rfl,am_rev yx⟩
  obtain ⟨i,p,g,M,D,P,_,coherent,w,_⟩ := hit
  have row := coherent e ⟨a,u⟩
  have eq : i=e := pin (.inl rfl)
    (fun z => (d i z).trans ((row z).trans (d e z).symm))
  subst i
  exact ⟨⟨p,g,M,D,P,au_marked d.reverse w⟩,pin⟩

/-- No stored assertion of a solution, datum, scalar separation, or
    reobservation is read to reconstruct the marked solution. -/
theorem hs_shared_recover (h : hs_shared Q e K L) :
    rax_solution Q e K L ∧ DistinctAxis Q e := by
  obtain ⟨side,fk,fl,uk,ul,o,_,_,_,zero,_,_,k,l,ops,_⟩ := h
  have one (H J : X → X → Prop) (pair : pmv_pair Q H J) (fix : H e e)
      (x y : X) (rx : Radial Q e x) (xy : H x y) : y=x := by
    have p : am_mul Q e o e x y := .inr ⟨H,J,pair,fix,xy⟩
    obtain ⟨_,_,⟨_,_,only⟩,_⟩ := ops e x am_unit (rw_align rx)
    exact ((only y).mp p).trans ((only x).mp am_one_left).symm
  have mark {A : X → X → X → Prop} (d : Equivalent Q (Links A))
      (fixed : ∀ x y z, hs_rebuild A x y z ↔ A x y z)
      (unit : ∀ i, (∃ j, ConstantRow A j i) ↔ i = e) :
      rw_at Q e ∧ DistinctAxis Q e := by
    obtain ⟨a,u⟩ := (unit e).mpr rfl
    exact hs_shared_entry d u ((fixed a a e).mpr (u a)) one
  obtain ⟨⟨j,g,M,D,P,w⟩,pin⟩ :=
    side.elim (fun d => mark d fk uk) (fun d => mark d fl ul)
  have same : SameRow Q o j := fun t =>
    ⟨fun q => (zero t q).elim,fun q => (ra_origin w t q).elim⟩
  have eq : o=j := pin (rw_exact pin (am_null w)) same
  subst j
  exact ⟨rax_recover.mpr ⟨⟨o,g,M,D,P,w⟩,(rax_formula w).mpr ⟨k,l⟩⟩,pin⟩

/-- A reduced characterization on just one face. The marked frame is
    part of hs_rebuild. The extra test uses only paired motions fixing e. -/
theorem hs_single_entry_iff :
    Concise.ContactInput.datum Q ↔
      ∃ (A : X → X → X → Prop) (e a : X),
        Equivalent Q (Links A) ∧ ConstantRow A a e ∧ hs_rebuild A a a e ∧
        ∀ H J, pmv_pair Q H J → H e e → ∀ x y, Radial Q e x → H x y → y=x := by
  constructor
  · intro h
    obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
    obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    obtain ⟨uk,ul⟩ := hs_exact_units s pin
    obtain ⟨faceK,faceL⟩ := hs_face_of s
    have one (H J : X → X → Prop) (pair : pmv_pair Q H J) (fix : H e e)
        (x y : X) (rx : Radial Q e x) (xy : H x y) : y=x := by
      have p : am_mul Q e o e x y := .inr ⟨H,J,pair,fix,xy⟩
      exact pin rx (am_congr w p am_one_left am_refl am_refl)
    rcases (hs_input_faces s).mp s with d | d
    · obtain ⟨a,u⟩ := (uk e).mpr rfl
      exact ⟨K,e,a,d,u,(hs_rebuild_kept faceK a a e).mpr (u a),one⟩
    obtain ⟨a,u⟩ := (ul e).mpr rfl
    exact ⟨L,e,a,d,u,(hs_rebuild_kept faceL a a e).mpr (u a),one⟩
  rintro ⟨_,e,_,d,u,hit,one⟩
  obtain ⟨w,pin⟩ := hs_shared_entry d u hit one
  exact op_prior.mp (rw_comparison.mpr ⟨e,w,pin⟩)

theorem hs_shared_record (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    pure_record K (pure_record L (hs_shared Q e K L)) ∧
    ∀ T, pure_chain K L (hs_shared Q e K L) T → VerifiedBit K T ∧ VerifiedBit L T := by
  have proof := hs_at_pair s pin
  exact ⟨(au_both (rax_solution_iff.mp s)).mpr proof,hs_exact_register _ proof X Q e K L s⟩

theorem hs_shared_iff :
    Concise.ContactInput.datum Q ↔
      ∃ e K L, pure_record K (pure_record L (hs_shared Q e K L)) := by
  constructor
  · intro h
    obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
    exact ⟨e,K,L,(hs_shared_record s pin).1⟩
  rintro ⟨e,K,L,record⟩
  have h := pure_record_read (pure_record_read record)
  exact hs_exact_criterion.mpr ⟨e,K,L,hs_shared_recover h⟩

#print axioms hs_shared
#print axioms hs_at_pair
#print axioms hs_shared_entry
#print axioms hs_single_entry_iff
#print axioms hs_shared_recover
#print axioms hs_shared_record
#print axioms hs_shared_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
