import RHRivalTransport
import RHReadingSplitMarks
import RHSelfDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)

variable {F : Type} [Fld F] {f : Pt F} {M D P : Pt F → Pt F → Prop}

/-- The negative scalar is the intrinsic opposite. Thus the two
    normalized tables differ just by conjugating the second input. -/
theorem rival_split_level (w : rw_marked ClaudeModel.Q pe po f M D P)
    (x y : Pt F) :
    ContactLevel Split.bilinear x y ↔ ContactLevel ClaudeModel.Q x (y.1†,y.2†) := by
  have off : ¬ ClaudeModel.Q (pe : Pt F) pe :=
    fun hit => one_ne_neg_one ((h_pe pe).symm.trans hit)
  have side := (bare_level w).2.resolve_left (fun d => off ((d pe pe).mpr (bare_level w).1))
  have pair := hs_model_scale_pair (F := F) neg_one_ne_zero
  have nn : (pe : Pt F) = sm (-𝟙) (sm (-𝟙) pe) :=
    pair_eq (by fring [sm,pe]) (by fring [sm,pe])
  have ne : ¬ SameRow ClaudeModel.Q (pe : Pt F) (sm (-𝟙) pe) := by
    intro same
    have eq : (𝟙 : F) = -𝟙 * 𝟙 := congrArg Prod.fst (row_inj same)
    exact one_ne_neg_one (eq.trans (mul1 _))
  have sq : am_mul ClaudeModel.Q pe po (sm (-𝟙) pe) (sm (-𝟙) pe) (pe : Pt F) :=
    am_of pair rfl nn
  have en := (an_order_two w sq).resolve_left ne
  have opp : IntrinsicSum ClaudeModel.Q (y.1†,y.2†) (Split.reflection y) po :=
    (an_left w en).mp (am_of pair rfl (pair_eq
      (by fring [sm,Split.reflection]) (by fring [sm,Split.reflection])))
  exact (rival_loop ⟨pe,Split.loop⟩ x y).trans (Split.column.trans
    ((rb_hit w.1 (an_map w).1 opp x).symm.trans (side x _)))

/-- The split plane has a unique answer at every input. The constant
    cells and their intrinsic opposites give back two distinct readings,
    with the second exactly the input relation. -/
theorem rival_split_read (w : rw_marked ClaudeModel.Q pe po f M D P) :
    let Q := Split.bilinear (F := F)
    let C := ContactArea (ContactLevel Q)
    let A := fun x y => ∀ p q z, C x y p z ↔ C x y q z
    let B := fun x y => ∃ b n, Origin A b ∧ IntrinsicSum A y n b ∧ A x n
    (∀ x y p, ∃ a, ∀ z, C x y p z ↔ z = a) ∧ ¬ Equivalent A B ∧ Equivalent Q B := by
  intro Q C A B
  let J := fun y : Pt F => (y.1†,y.2†)
  have back : ∀ y, J (J y) = y := fun y => pair_eq (cjJ y.1) (cjJ y.2)
  have off : ¬ ClaudeModel.Q (pe : Pt F) pe :=
    fun hit => one_ne_neg_one ((h_pe pe).symm.trans hit)
  have yes : ∃ i, Q i i := ⟨pe,Split.loop⟩
  have s : ∀ x y, ContactLevel Q x y → ContactLevel Q y x :=
    fun x y h => (rival_loop yes y x).mpr (Split.symmetric x y ((rival_loop yes x y).mp h))
  obtain ⟨⟨_,v⟩,_⟩ := bare_transfer w (bare_level w).2
  have col : ∀ x y, ContactLevel Q x y ↔ ContactLevel ClaudeModel.Q x (J y) :=
    rival_split_level w
  have move := rival_area_move s v.1 back col
  have first (x y : Pt F) : A x y ↔ ClaudeModel.Q x (J y) := by
    apply Iff.trans _ ((bare_read w).2 off x (J y)).symm
    exact ⟨fun h p q z => (move x y p z).symm.trans ((h p q z).trans (move x y q z)),
      fun h p q z => (move x y p z).trans ((h p q z).trans (move x y q z).symm)⟩
  have sym : ∀ x y, A x y → A y x := by
    intro x y hit
    have eq : h y (J x) = h x (J y) := by
      change h y (x.1†,x.2†) = h x (y.1†,y.2†)
      fring [h]
    exact (first y x).mpr (eq.trans ((first x y).mp hit))
  have second : Equivalent Q B := by
    intro x y
    apply Iff.trans (show Q x y ↔ Q y x from ⟨Split.symmetric x y,Split.symmetric y x⟩)
    apply Iff.trans (rival_loop yes y x).symm
    apply Iff.trans (col y x)
    apply Iff.trans (show ContactLevel ClaudeModel.Q y (J x) ↔ ContactLevel ClaudeModel.Q (J x) y
      from ⟨v.1 _ _,v.1 _ _⟩)
    have side := (bare_level w).2.resolve_left (fun d => off ((d pe pe).mpr (bare_level w).1))
    apply Iff.trans (side (J x) y).symm
    apply Iff.trans (bare_opposite w (fun _ _ => Iff.rfl) (J x) y)
    exact exists_congr (fun b => exists_congr (fun n =>
      and_congr (rival_origin_move back first b).symm
        (and_congr (rival_sum_move sym w.1 back first y n b).symm
          ⟨fun hit => sym n x ((first n x).mpr (Q_symm hit)),
            fun hit => Q_symm ((first n x).mp (sym x n hit))⟩)))
  refine ⟨?_,?_,second⟩
  · intro x y p
    obtain ⟨a,ans⟩ := (bare_formula w).1 x (J y) p
    exact ⟨a,fun z => (move x y p z).trans ((ans z).trans
      ⟨fun row => row_inj row,fun eq => by cases eq; exact am_refl⟩)⟩
  intro both
  have hit := (first pe pe).mp ((both pe pe).mpr ((second pe pe).mp Split.loop))
  have jp : J pe = pe := by
    change ((𝟙 : F)†,(𝟘 : F)†) = pe
    exact pair_eq (by fring [pe]) (by fring [pe])
  rw [jp] at hit
  exact off hit

/-- Exact return and literal uniqueness of every answer coexist with
    failure of the point law, even on the constructed infinite plane. -/
theorem rival_split :
    let Q := Split.bilinear (F := Complex)
    let C := ContactArea (ContactLevel Q)
    let A := fun x y => ∀ p q z, C x y p z ↔ C x y q z
    let B := fun x y => ∃ b n, Origin A b ∧ IntrinsicSum A y n b ∧ A x n
    let ret := fun x y => ((∃ i, Q i i) ∧ B x y) ∨ ((¬ ∃ i, Q i i) ∧ A x y)
    (∀ x y p, ∃ a, ∀ z, C x y p z ↔ z = a) ∧ ¬ Equivalent A B ∧ Equivalent Q ret ∧
    ¬ (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ¬ Concise.ContactInput.datum Q := by
  intro Q C A B ret
  obtain ⟨R,N,base⟩ := hs_model_base Complex
  obtain ⟨o,f,M,D,P,w⟩ := un_support.mpr (hs_frame_support.mp
    ⟨po,pf,R,N,base,hs_constructed_closure⟩)
  have zo := origin_iff'.mp (ra_origin w)
  subst o
  obtain ⟨ans,diff,read⟩ := rival_split_read w
  have yes : ∃ i, Q i i := ⟨pe,Split.loop⟩
  refine ⟨ans,diff,?_,?_,Split.no_datum⟩
  · exact fun x y => (read x y).trans
      ⟨fun t => .inl ⟨yes,t⟩,fun t => (t.resolve_right (fun s => s.1 yes)).2⟩
  intro point
  obtain ⟨i,sq⟩ := Split.squares (-𝟙)
  obtain ⟨x,hit,miss⟩ := Split.isotropic i sq
  exact (self_point_iff Split.blank).mp point x
    (fun t xt => miss t (frame_direction.mp xt)) pe hit

#print axioms rival_split_level
#print axioms rival_split_read
#print axioms rival_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
