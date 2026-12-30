import HOExample
import HOForth
import HOShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- The observable action, both signs and the independent one-step
    diagonal comparison at every unit and every recovered multiplier. -/
theorem ho_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      (∃ i b, Turn Q e o i ∧ PlaneFrame Q e o e e b) ∧
      IndexSum Q o HOPlaces (HOSum Q o) ∧
      (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop) (φ ρ : α → X) (j : X),
        IndexSum Q o I F ∧ HPMode Q e o K L o I F R φ ρ ∧
        HTEigen Q e o F R o ((e,φ),(j,ρ)) ((o,φ),(e,ρ)) ∧
        HOAction Q e o F R ((e,φ),(j,ρ)) ((o,φ),(e,ρ))) ∧
      (∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop) (φ ρ : α → X) h k,
        IndexSum Q o I F → R φ ρ → HTEigen Q e o F R h ((e,φ),(k,ρ)) ((h,φ),(e,ρ)) →
          HOAction Q e o F R ((e,φ),(k,ρ)) ((h,φ),(e,ρ))) ∧
      (∀ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop) (A E : X × (α → X)),
        IndexSum Q o I F → HTForth Q e o F R A E →
          HOSeen Q e o F (fun φ => ∃ ρ, R φ ρ) A ∧ HOSeen Q e o F (fun ρ => ∃ φ, R φ ρ) E) ∧
      ∀ p, Aligned Q e p → ∃ r n q, am_star Q e o p r ∧ am_mul Q e o p r n ∧
        IntrinsicSum Q e n q ∧ ro_positive Q e o q ∧
        (∀ A, HOSeen Q e o (HOSum Q o) (fun φ => ∃ ρ, HOEdge Q e o K L p φ ρ) A ↔ ∃ x, HOAt Q e o A o x) ∧
        (∀ B, HOSeen Q e o (HOSum Q o) (fun ρ => ∃ φ, HOEdge Q e o K L p φ ρ) B ↔ ∃ y, HORsp Q e o r B y) ∧
        (∀ U, HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) U ↔ ∃ x y, HORep Q e o r U x y) ∧
        (∀ U, HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) U ↔
          (∃ E, HTForth Q e o (HOSum Q o) (HOEdge Q e o K L p) U.1 E) ∧
          (∃ A, HTForth Q e o (HOSum Q o) (HOEdge Q e o K L p) A U.2)) ∧
        (∀ x y, ∃ U, HORep Q e o r U x y) ∧
        (∀ U, HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) U → ∃ V, HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V) ∧
        (∀ U V, HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ↔ HOTest Q e o (HOSum Q o) (HOEdge Q e o K L p) U V) ∧
        (∀ U V Y x y u v, HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V →
          HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U Y → HORep Q e o r V x y → HORep Q e o r Y u v →
          SameRow Q x u ∧ SameRow Q y v) ∧
        (∀ U V x y z t, HORep Q e o r U x y → HORep Q e o r V z t →
          (HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ↔ am_mul Q e o q y z ∧ SameRow Q t x)) ∧
        (∀ U V W x y z t, HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V →
          HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) V W → HORep Q e o r U x y → HORep Q e o r W z t →
          am_mul Q e o q x z ∧ am_mul Q e o q y t) ∧
        (∀ h U V x y, HORep Q e o r U x y →
          (HOEigen Q e o K L p h U V ↔ HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ∧
            ¬ SameRow Q y o ∧ am_mul Q e o h y x ∧ am_mul Q e o h h q)) ∧
        (∀ h, (∃ U V, HOEigen Q e o K L p h U V) ↔ am_mul Q e o h h q) ∧
        (∀ h, Aligned Q e h →
          ((∀ u v, ∃ x y, HOShift Q e o K L p r h x y u v ∧
            ∀ a b, HOShift Q e o K L p r h a b u v → SameRow Q a x ∧ SameRow Q b y) ↔
            ¬ am_mul Q e o h h q)) ∧
        (∃ h g, IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
          am_star Q e o h h ∧ am_star Q e o g g ∧ am_mul Q e o h h q ∧ am_mul Q e o g g q ∧
          ∀ t, (∃ U V, HOEigen Q e o K L p t U V) ↔ SameRow Q t h ∨ SameRow Q t g) ∧
        (∀ b i h d, PlaneFrame Q e o e e b → Turn Q e o i → am_mul Q e o i h d →
          Aligned Q e h → (HODiagonal Q e o K L p d b ↔ GraphNull Q e o K L d HOPlaces (HOSum Q o) (HOEdge Q e o K L p)) ∧
          (HODiagonal Q e o K L p d b ↔ ∃ U V, HOEigen Q e o K L p h U V)) ∧
        ((¬ GraphNull Q e o K L o HOPlaces (HOSum Q o) (HOEdge Q e o K L p)) ∧
          (∃ U V W a b, HTEigen Q e o (HOSum Q o) (HOEdge Q e o K L p) o U V ∧
            HTAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U W ∧
            HTPair Q e o (HOSum Q o) W W a ∧ ¬ SameRow Q a o ∧
            HTPair Q e o (HOSum Q o) V W b ∧ SameRow Q b o) ∧
          ¬ ∃ U V, HOEigen Q e o K L p o U V) ∧
        (∀ i b, Turn Q e o i → PlaneFrame Q e o e e b → ∃ h d U V, am_mul Q e o i h d ∧ ¬ SameRow Q h o ∧
          HOEigen Q e o K L p h U V ∧ GraphNull Q e o K L d HOPlaces (HOSum Q o) (HOEdge Q e o K L p) ∧
          HODiagonal Q e o K L p d b)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨b,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  refine ⟨⟨i,b,hi,fr⟩,ho_idx w,ho_zero w k' l' hi,
    fun _ _ _ _ _ _ _ _ => ho_retain w,fun _ _ _ _ _ _ => ho_ends w,?_⟩
  intro p rp
  obtain ⟨r,_,pr,_⟩ := am_star_total w rp
  obtain ⟨n,pn,_⟩ := am_total w rp r
  obtain ⟨q,en⟩ := (an_group w).reversible.toProbeSum.total e n
  refine ⟨r,n,q,pr,pn,en,ho_positive w pr pn en,
    fun _ => ho_input w k' l' pr,fun _ => ho_response w k' l' pr,
    fun _ => ho_space w k' l' pr,fun _ => ho_forth w k' l' pr,ho_present w k' l' pr,
    fun _ => ho_exists w k' l' pr pn en,fun _ _ => ho_self w k' l' pr pn en,
    fun _ _ _ _ _ _ _ act => ho_only w k' l' pr pn en (ho_symmetry w act),?_,
    fun _ _ _ _ _ _ _ => ho_square w k' l' pr pn en,
    fun _ _ _ _ _ => ho_eigen w k' l' pr pn en,
    fun _ => ho_live w k' l' pr pn en,fun _ => ho_resolve w k' l' pr pn en,
    ho_roots w k' l' pr pn en,
    fun _ _ _ _ => ho_compare w k' l' pr pn en,ho_boundary w k' l' pr pn en,
    fun _ _ => ho_example w k' l' pr pn en⟩
  intro U V x y z t one two
  exact ⟨fun act => ho_law w k' l' pr pn en one two (ho_symmetry w act),
    fun law => ho_make w k' l' pr pn en one two law.1 law.2⟩

/-- The recovered closed solution has a genuine zero in the earlier
    example and a live common diagonal for every repeated edge. -/
theorem ho_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o i b : X) (K L : X → X → X → Prop),
      Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧ Turn Q e o i ∧ PlaneFrame Q e o e e b ∧
      (∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
        (R : (α → X) → (α → X) → Prop) (φ ρ : α → X) (j : X),
        IndexSum Q o I F ∧ HPMode Q e o K L o I F R φ ρ ∧
        HTEigen Q e o F R o ((e,φ),(j,ρ)) ((o,φ),(e,ρ)) ∧
        HOAction Q e o F R ((e,φ),(j,ρ)) ((o,φ),(e,ρ))) ∧
      ∀ p, Aligned Q e p → ((¬ GraphNull Q e o K L o HOPlaces (HOSum Q o) (HOEdge Q e o K L p)) ∧
        (∃ U V W a b, HTEigen Q e o (HOSum Q o) (HOEdge Q e o K L p) o U V ∧
          HTAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U W ∧
          HTPair Q e o (HOSum Q o) W W a ∧ ¬ SameRow Q a o ∧
          HTPair Q e o (HOSum Q o) V W b ∧ SameRow Q b o) ∧
        ¬ ∃ U V, HOEigen Q e o K L p o U V) ∧
        ∃ h d U V, am_mul Q e o i h d ∧ ¬ SameRow Q h o ∧
          HOEigen Q e o K L p h U V ∧ GraphNull Q e o K L d HOPlaces (HOSum Q o) (HOEdge Q e o K L p) ∧
          HODiagonal Q e o K L p d b := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,pair,⟨⟨i,b,hi,fr⟩,_,zero,_,_,all⟩,_⟩ :=
    (ho_return (polar_recover sol ee)).2 e ee
  refine ⟨X,Q,e,o,i,b,K,L,ee,origin,pair,hi,fr,zero,?_⟩
  intro p rp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,boundary,sample⟩ := all p rp
  exact ⟨boundary,sample i b hi fr⟩

#print axioms ho_return
#print axioms ho_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
