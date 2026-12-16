import SignedExactLocal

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

/-- Keep the reference line unconditionally. Membership of any
    remaining point can instead be certified by Z. -/
def hs_exact_slice (Q : X → X → Prop) (e : X) (Z : Prop)
    (x y : {a // Aligned Q e a ∨ Z}) := Q x.val y.val

variable {Z : Prop}

theorem hs_exact_slice_full (z : Z) :
    Bridge (hs_exact_slice Q e Z) Q (fun x y => x.val = y) := by
  refine ⟨fun x => ⟨x.val,rfl⟩,fun y => ⟨⟨y,.inr z⟩,rfl⟩,?_⟩
  rintro x y u v rfl rfl
  exact Iff.rfl

/-- A refutation of the absence of Z suffices to preserve alignment.
    Only the decidable ambient comparison needs to be recovered. -/
theorem hs_exact_slice_line (s : hs_focus Q e o) (nn : ¬ ¬ Z)
    (x y : {a // Aligned Q e a ∨ Z}) :
    Aligned (hs_exact_slice Q e Z) x y ↔ Aligned Q x.val y.val := by
  constructor
  · intro along
    apply (hs_focus_split s x.val y.val).resolve_right
    intro miss
    apply nn
    intro z
    have d := hs_exact_slice_full (Q := Q) (e := e) z
    exact miss ((ir_aligned d (x := x) (y := y) rfl rfl).mp along)
  intro al
  apply rw_line.mp
  rcases rw_line.mpr al with same|apart
  · exact .inl (fun t => same t.val)
  exact .inr (fun ⟨t,l,r⟩ => apart ⟨t.val,l,r⟩)

/-- The complete triple relation restricts to this carrier. A column
    witness outside the carrier is unnecessary on the reference line. -/
theorem hs_exact_slice_col (s : hs_focus Q e o) (nn : ¬ ¬ Z)
    (x y z : {a // Aligned Q e a ∨ Z}) :
    hs_col (hs_exact_slice Q e Z) x y z ↔ hs_col Q x.val y.val z.val := by
  have line := hs_exact_slice_line s nn
  apply hs_col_read.trans
  apply Iff.trans _ hs_col_read.symm
  constructor
  · rintro (⟨a,b,c⟩|⟨t,u,v,w⟩)
    · exact .inl ⟨(line x y).mp a,(line x z).mp b,(line y z).mp c⟩
    exact .inr ⟨t.val,u,v,w⟩
  rintro (⟨a,b,c⟩|⟨t,u,v,w⟩)
  · exact .inl ⟨(line x y).mpr a,(line x z).mpr b,(line y z).mpr c⟩
  have contact (h : Z) : ∃ a, hs_exact_slice Q e Z x a ∧
      hs_exact_slice Q e Z y a ∧ hs_exact_slice Q e Z z a := ⟨⟨t,.inr h⟩,u,v,w⟩
  rcases x.property with ex|h
  · rcases y.property with ey|h
    · rcases z.property with ez|h
      · have join {a b : X} (ea : Aligned Q e a) (eb : Aligned Q e b) :=
          hs_focus_join s (hs_focus_live s) (total_aligned_flip ea) eb
        exact .inl ⟨(line x y).mpr (join ex ey),(line x z).mpr (join ex ez),
          (line y z).mpr (join ey ez)⟩
      exact .inr (contact h)
    exact .inr (contact h)
  exact .inr (contact h)

/-- A triple symmetry carrying the blank to the reference can be
    chosen to take the reference back to the blank as well. -/
theorem hs_exact_slice_flip (s : hs_focus Q e o) (pin : DistinctAxis Q e)
    (g : hs_col_action Q G) (oe : G o e) :
    ∃ T, hs_col_action Q T ∧ T o e ∧ ∀ {x y}, T x y → (Aligned Q e x ↔ Aligned Q e y) := by
  obtain ⟨b,bo⟩ := g.2.1 o
  have nb : ¬ Origin Q b := by
    intro blank
    have eq := (hs_focus_transport s g oe bo).mp (hs_shift_blank s.2.1 blank)
    exact hs_focus_live s (fun t h => s.2.1 t ((eq t).mp h))
  obtain ⟨D,H,J,a,d,ba,h,ea⟩ := hs_focus_path s nb
  have fix {u : X} (blank : Origin Q u) : u=o :=
    pin (rw_exact pin (hs_axis_zero s.2.1 e)) (hs_shift_blank blank s.2.1)
  obtain ⟨u,ou⟩ := h.1.1 o
  have uo := fix ((sc_origin h ou).mp s.2.1)
  obtain ⟨v,vo⟩ := d.right o
  have eq := fix ((d.origin vo).mpr s.2.1)
  subst u
  subst v
  let T := Chain (Chain H (Reverse D)) G
  have act : hs_col_action Q T :=
    hs_col_chain (hs_col_chain (hs_focus_pair h) (hs_focus_bridge d.flip)) g
  have ot : T o e := ⟨o,⟨o,ou,vo⟩,oe⟩
  have et : T e o := ⟨b,⟨a,ea,ba⟩,bo⟩
  refine ⟨T,act,ot,?_⟩
  intro x y xy
  have rev : hs_col Q e o y ↔ Aligned Q e y := by
    apply hs_col_read.trans
    refine ⟨?_,fun ey => .inl ⟨hs_axis_zero s.2.1 e,ey,hs_col_blank s.2.1 y⟩⟩
    rintro (⟨_,ey,_⟩|⟨t,_,ot',_⟩)
    · exact ey
    exact (s.2.1 t ot').elim
  exact (hs_col_pivot s.2.1).symm.trans ((act.2.2 ot et xy).trans rev)

/-- Both a paired movement and the chosen triple symmetry preserve
    membership. Totality and surjectivity are inherited together. -/
theorem hs_exact_slice_total (Z : Prop)
    (l : ∀ x, ∃ y, G x y) (r : ∀ y, ∃ x, G x y)
    (line : ∀ {x y}, G x y → (Aligned Q e x ↔ Aligned Q e y)) :
    let Y := {a // Aligned Q e a ∨ Z}
    (∀ x : Y, ∃ y : Y, G x.val y.val) ∧ (∀ y : Y, ∃ x : Y, G x.val y.val) := by
  constructor
  · intro x
    obtain ⟨y,xy⟩ := l x.val
    exact ⟨⟨y,x.property.imp (line xy).mp id⟩,xy⟩
  intro y
  obtain ⟨x,xy⟩ := r y.val
  exact ⟨⟨x,y.property.imp (line xy).mpr id⟩,xy⟩

theorem hs_exact_slice_motion (s : hs_focus Q e o) (nn : ¬ ¬ Z) (h : LineMotion Q H) :
    LineMotion (hs_exact_slice Q e Z) (fun x y => H x.val y.val) := by
  obtain ⟨l,r⟩ := hs_exact_slice_total Z h.1 h.2.1 (fun xy => h.2.2 xy e)
  have line := hs_exact_slice_line s nn
  exact ⟨l,r,fun {x y} xy k =>
    (line k x).trans ((h.2.2 xy k.val).trans (line k y).symm)⟩

#print axioms hs_exact_slice
#print axioms hs_exact_slice_full
#print axioms hs_exact_slice_line
#print axioms hs_exact_slice_col
#print axioms hs_exact_slice_flip
#print axioms hs_exact_slice_total
#print axioms hs_exact_slice_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
