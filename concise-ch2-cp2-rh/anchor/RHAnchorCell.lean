import RHRegisterContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- A scalar acting on a proposed unit reproduces itself precisely when
    the scalar is blank or the input has the true unit row. -/
theorem anchor_scalar (w : rw_marked Q e o f M D P) (az : Aligned Q e z) :
    am_mul Q e o z p z ↔ Origin Q z ∨ Contact.Row Q e p := by
  constructor
  · rintro (⟨zo,_⟩|⟨_,_,pair,ez,pz⟩)
    · exact .inl ((am_is_zero w).mpr zo)
    exact .inr ((ge_rows (am_exact w pair) ez pz).mpr am_refl)
  rintro (blank|row)
  · have zo := (am_is_zero w).mp blank
    exact .inl ⟨zo,zo⟩
  exact am_move w (am_one_right w az) am_refl row am_refl

/-- An individual reported value tests a proposed unit against the
    action computed from the relation alone. This works on either face. -/
theorem anchor_read (s : rax_solution Q e K L) (x y z p : X) :
    (K x y z → (CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔
      Origin Q z ∨ Contact.Row Q e p)) ∧
    (L x y z → (CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔
      Origin Q z ∨ Contact.Row Q e p)) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have cell := act_cell s (ra_origin w) x y p z
  obtain ⟨ak,uk,_⟩ := compact_entries w k
  obtain ⟨al,ul,_⟩ := partner_entries w l
  exact ⟨fun h => cell.1.trans ((act_apply w uk h).trans (anchor_scalar w (ak x y z h))),
    fun h => cell.2.trans ((act_apply w ul h).trans (anchor_scalar w (al x y z h)))⟩

/-- At one and the same cell the compact and partner outputs cannot
    both be blank. Otherwise the pairing is both the unit and its opposite. -/
theorem anchor_separate (s : rax_solution Q e K L) (ka : K x y a) (lb : L x y b) :
    Origin Q a → Origin Q b → False := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨r,xr,ra⟩ := (k x y a).mp ka
  obtain ⟨t,u,c,xt,tu,uc,cb⟩ := (l x y b).mp lb
  intro zero blank
  have er := (ac_shift_zero w ra).mp ((am_is_zero w).mp zero)
  have eu := (ac_shift_zero w uc).mp ((ac_recip_zero w cb).mp ((am_is_zero w).mp blank))
  have te := an_unique w (an_swap w tu) (an_swap w eu)
  exact an_distinct w er (am_rev (am_trans (ap_unique w xr xt) te))

/-- Both readings at an arbitrary cell, including a pole, always
    identify the full unit row. No test for a preferred cell is needed. -/
theorem anchor_pair (s : rax_solution Q e K L) (ka : K x y a) (lb : L x y b) (p : X) :
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p a ∧
      CellAction Q (CalSecond (Contact.Agree Q)) x y p b) ↔ Contact.Row Q e p := by
  have first := (anchor_read s x y a p).1 ka
  have second := (anchor_read s x y b p).2 lb
  refine ⟨fun ⟨u,v⟩ => ?_,fun r => ⟨first.mpr (.inr r),second.mpr (.inr r)⟩⟩
  exact (first.mp u).elim (fun zero =>
    (second.mp v).resolve_left (anchor_separate s ka lb zero)) id

/-- The two tables can be read at every name selected by the sample. -/
theorem anchor_tables (s : rax_solution Q e K L) (ka : K x y a) (lb : L x y b) :
    let C := CellAction Q (CalFirst (Contact.Agree Q))
    let B := CellAction Q (CalSecond (Contact.Agree Q))
    let test (p : X) := C x y p a ∧ B x y p b
    (∃ p, test p) ∧
    (∀ u v z, K u v z ↔ ∃ p, test p ∧ C u v p z) ∧
    (∀ u v z, L u v z ↔ ∃ p, test p ∧ B u v p z) := by
  intro C B test
  have atE : test e := (anchor_pair s ka lb e).mpr am_refl
  have sol (p : X) (h : test p) := hs_rebase_solution s ((anchor_pair s ka lb p).mp h)
  refine ⟨⟨e,atE⟩,?_,?_⟩
  · intro u v z
    exact ⟨fun k => ⟨e,atE,(act_read s u v z).1.mpr k⟩,
      fun ⟨p,h,r⟩ => (act_read (sol p h) u v z).1.mp r⟩
  intro u v z
  exact ⟨fun l => ⟨e,atE,(act_read s u v z).2.mpr l⟩,
    fun ⟨p,h,r⟩ => (act_read (sol p h) u v z).2.mp r⟩

#print axioms anchor_scalar
#print axioms anchor_read
#print axioms anchor_separate
#print axioms anchor_pair
#print axioms anchor_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
