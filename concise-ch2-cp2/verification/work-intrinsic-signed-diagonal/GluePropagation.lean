import GlueLocal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

/-- The relation may be multivalued. A common neighbour reads the
    same left multiplier from both of the incident links. -/
theorem overlap_scale (all : ∀ Z : Pt F, Z ≠ po → ∃ W, M Z W)
    (rad : ∀ Z W, Z ≠ po → M Z W → ∃ c, W=sm c Z)
    (keep : ∀ X Y U V, M X U → M Y V → Q X Y → Q U V)
    (mx : M X (sm a X)) (my : M Y (sm b Y)) (hd : det X Y ≠ 𝟘) : a=b := by
  obtain ⟨Z,xz,yz⟩ := common hd
  have nz : Z ≠ po := fun e => not_Q_po X (e ▸ Q_symm xz)
  obtain ⟨W,w⟩ := all Z nz
  obtain ⟨c,rfl⟩ := rad Z W nz w
  have ac : a*c†=𝟙 := (adjacent_scales xz).mp (keep _ _ _ _ mx w xz)
  have bc : b*c†=𝟙 := (adjacent_scales yz).mp (keep _ _ _ _ my w yz)
  have nc : c†≠𝟘 := fun e => Fld.one_ne_zero (F:=F) (ac.symm.trans (by rw [e,mul_zero]))
  exact mul_cancel nc ((mulC _ _).trans ((ac.trans bc.symm).trans (mulC _ _)))

/-- A point is independent of at least one of the marks. Therefore the
    overlap calculation reaches every nonorigin point, with no assumption
    that the map on points is single-valued, onto, or linear. -/
theorem radial_closure (all : ∀ X : Pt F, X ≠ po → ∃ U, M X U)
    (rad : ∀ X U, X ≠ po → M X U → ∃ c, U=sm c X)
    (keep : ∀ X Y U V, M X U → M Y V → Q X Y → Q U V) :
    ∃ a : F, a*a†=𝟙 ∧ ∀ X U, X ≠ po → M X U → U=sm a X := by
  obtain ⟨U,u⟩ := all pe pe_ne
  obtain ⟨V,v⟩ := all pf pf_ne
  obtain ⟨a,rfl⟩ := rad _ _ pe_ne u
  obtain ⟨b,rfl⟩ := rad _ _ pf_ne v
  have ef : det (pe : Pt F) pf ≠ 𝟘 := by
    rw [show det (pe : Pt F) pf=𝟙 by fring [det,pe,pf]]
    exact Fld.one_ne_zero
  obtain rfl := overlap_scale all rad keep u v ef
  have pin : ∀ X U, X ≠ po → M X U → U=sm a X := by
    intro X U nx m
    obtain ⟨c,rfl⟩ := rad _ _ nx m
    rcases Fld.dec (det pe X) 𝟘 with ze|ne
    · have nf : det pf X ≠ 𝟘 := by
        intro zf
        rw [show det pe X=X.2 by fring [det,pe]] at ze
        rw [show det pf X= -X.1 by fring [det,pf]] at zf
        exact nx (pair_eq (neg_inj (zf.trans neg_zero.symm)) ze)
      rw [overlap_scale all rad keep v m nf]
    rw [overlap_scale all rad keep u m ne]
  obtain ⟨Z,hz⟩ := nbr (pe_ne (F:=F))
  have nz : Z ≠ po := fun e => not_Q_po pe (e ▸ Q_symm hz)
  obtain ⟨W,w⟩ := all Z nz
  have adj := keep _ _ _ _ u w hz
  rw [pin Z W nz w] at adj
  exact ⟨a,(adjacent_scales hz).mp adj,pin⟩

/-- Pointwise self tests together with the old zero cells suffice to
    force a single compatible operator across all active rows. -/
theorem local_rigidity (all : ∀ X : Pt F, X ≠ po → ∃ U, M X U)
    (probe : ∀ X U, X ≠ po → M X U →
      (compact U (boost X (𝟘,X))).2 = (boost X (compact U (𝟘,X))).2)
    (keep : ∀ X Y U V, M X U → M Y V → compactPoint X Y=po → compactPoint U V=po) :
    ∃ a : F, a*a = -𝟙 ∧ a† = -a ∧ CycleForms.Compatible (sm a) ∧
      ∀ X U, X ≠ po → M X U → U=sm a X := by
  have rad : ∀ X U, X ≠ po → M X U → ∃ c, U=sm c X := by
    intro X U nx m
    obtain ⟨c,_,eq⟩ := (self_probe nx).mp (probe _ _ nx m)
    exact ⟨c,eq⟩
  obtain ⟨a,unit,pin⟩ := radial_closure all rad (fun X Y U V x y xy =>
    (zero_cell U V).mp (keep _ _ _ _ x y ((zero_cell X Y).mpr xy)))
  obtain ⟨U,m⟩ := all pe pe_ne
  obtain ⟨c,sc,eq⟩ := (self_probe pe_ne).mp (probe _ _ pe_ne m)
  have sk : a† = -a := (scalar_on_live pe_ne (eq.symm.trans (pin _ _ pe_ne m))) ▸ sc
  have sq : a*a= -𝟙 := by rw [sk,mul_neg] at unit; rw [←unit,neg_neg]
  exact ⟨a,sq,sk,(exact_iff _).mpr ⟨a,sq,sk,fun _ => rfl⟩,pin⟩

#print axioms overlap_scale
#print axioms radial_closure
#print axioms local_rigidity
end Concise.FieldModel.SectionGlue
