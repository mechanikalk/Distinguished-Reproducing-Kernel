import CoordCut

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- Every positive target gives a bounded, inhabited class of real rows,
    stable under changes of name and decidable on the real line. -/
def cq_regular (Q : X → X → Prop) (e o : X) (S : X → Prop) :=
  (∀ x, S x → am_star Q e o x x) ∧ (∀ x y, S x → SameRow Q x y → S y) ∧
  (∀ x, am_star Q e o x x → S x ∨ ¬ S x) ∧
  (∃ x, S x) ∧ ∃ s, cq_upper Q e o S s

theorem cq_regular_cut (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    cq_regular Q e o (cq_cut Q e o d) :=
  ⟨fun _ h => ro_self w h.1.1,fun _ _ => cq_names w,fun _ => cq_decide w pd,cq_bounds w pd⟩

theorem cq_root (w : rw_marked Q e o f M D P) (pd : ro_positive Q e o d) :
    (∃ s, cq_lub Q e o (cq_cut Q e o d) s) ↔ pz_cube Q e o d :=
  Iff.trans ⟨fun ⟨_,h⟩ => ⟨_,(cq_lub_iff w pd).mp h⟩,
    fun ⟨_,h⟩ => ⟨_,(cq_lub_iff w pd).mpr h⟩⟩ (cq_modulus w pd).symm

/-- Either unit column detects exactly the same order gap. -/
theorem cq_column (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (pd : ro_positive Q e o d) :
    let S := cq_cut Q e o d
    cq_regular Q e o S ∧
      (∀ s, cq_lub Q e o S s ↔ ro_positive Q e o s ∧ cq_cube Q e o s d) ∧
      ((∃ x, K x e d) ↔ ∃ s, cq_lub Q e o S s) ∧
      ((∃ x, L x e d) ↔ ∃ s, cq_lub Q e o S s) :=
  ⟨cq_regular_cut w pd,fun _ => cq_lub_iff w pd,
    (pz_column w r).trans (cq_root w pd).symm,(pz_partner_column w r).trans (cq_root w pd).symm⟩

theorem cq_double (w : rw_marked Q e o f M D P) (ee : IntrinsicSum Q e e d) :
    tx_root Q e o ↔ ∃ s, cq_lub Q e o (cq_cut Q e o d) s := by
  have pe := ro_unit w
  apply Iff.trans _ (cq_root w (ro_rise w pe.1 pe ee)).symm
  constructor
  · rintro ⟨a,x,y,ea,xx,xy⟩
    have ad := (an_group w).single ea ee
    exact ⟨x,y,xx,am_move w xy am_refl am_refl ad⟩
  rintro ⟨x,y,xx,xy⟩
  exact ⟨d,x,y,ee,xx,xy⟩

/-- Two different strengths of the supremum property. Both are tested
    as propositions. Neither is assumed in the recovery. -/
def cq_decided (Q : X → X → Prop) (e o : X) :=
  ∀ S, cq_regular Q e o S → ∃ s, cq_lub Q e o S s

def cq_complete (Q : X → X → Prop) (e o : X) :=
  ∀ S : X → Prop, (∀ x, S x → am_star Q e o x x) →
    (∃ x, S x) → (∃ s, cq_upper Q e o S s) → ∃ s, cq_lub Q e o S s

theorem cq_restrict (h : cq_complete Q e o) : cq_decided Q e o :=
  fun S r => h S r.1 r.2.2.2.1 r.2.2.2.2

theorem cq_binary (w : rw_marked Q e o f M D P) (h : cq_complete Q e o) (Z : Prop) :
    ¬ Z ∨ ¬ ¬ Z := by
  let S := fun x => SameRow Q x o ∨ Z ∧ SameRow Q x e
  have pe := (ro_pos_iff w).mp (ro_unit w)
  have re : ∀ x, S x → am_star Q e o x x := by
    rintro x (r|⟨_,r⟩)
    · exact am_star_move w am_star_zero (am_rev r) (am_rev r)
    exact am_star_move w am_star_one (am_rev r) (am_rev r)
  have up : cq_upper Q e o S e := by
    refine ⟨am_star_one,?_⟩
    rintro x (r|⟨_,r⟩) l
    · exact ro_reverse w pe (ro_lt_rows w l am_refl r)
    exact ro_strict w l (am_rev r)
  obtain ⟨s,cap,least⟩ := h S re ⟨o,.inl am_refl⟩ ⟨e,up⟩
  rcases ro_total w am_star_zero cap.1 with r|lt|gt
  · exact .inl (fun z => cap.2 e (.inr ⟨z,am_refl⟩) (ro_lt_rows w pe r am_refl))
  · refine .inr (fun nz => least o ⟨am_star_zero,?_⟩ lt)
    rintro x (r|⟨z,_⟩) l
    · exact ro_strict w l (am_rev r)
    exact nz z
  exact False.elim (cap.2 o (.inl am_refl) gt)

#print axioms cq_regular
#print axioms cq_regular_cut
#print axioms cq_root
#print axioms cq_column
#print axioms cq_double
#print axioms cq_decided
#print axioms cq_complete
#print axioms cq_restrict
#print axioms cq_binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
