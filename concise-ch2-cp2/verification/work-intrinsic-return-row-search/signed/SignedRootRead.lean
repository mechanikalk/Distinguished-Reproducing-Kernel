import SignedPencilPaths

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

/-- The conjugate of the inverse partner has the same rows as the
    motion. If the two original motions also agree at e after inversion,
    the motion commutes with the perpendicular symmetry on every row. -/
theorem hs_root_commutes (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (h : sc_pair Q H G) (ei : H e i) (je : G j e) (ij : SameRow Q i j)
    (xu : H x u) (xv : R x v) (ut : R u t) (vs : H v s) :
    SameRow Q t s := by
  obtain ⟨C,p,sat⟩ := ge_saturate h
  have m := pmv_of (sc_join p (sc_swap sym h))
  intro z
  obtain ⟨a,za⟩ := h.1.1 z
  obtain ⟨b,ab⟩ := h.2.1.1 a
  have zb := rw_motion_fixed (x := z) (z := b) sym axes off m
    ⟨j,sat _ _ _ ei ij,je⟩ ⟨a,sat _ _ _ za (fun _ => Iff.rfl),ab⟩
  have move := hs_pencil_balance sym rot fe zero slide oe axes off h za xu xv ut
  have av : Q a v ↔ Q v a := ⟨sym _ _,sym _ _⟩
  have zt : Q t z ↔ Q z t := ⟨sym _ _,sym _ _⟩
  exact zt.trans (move.symm.trans (av.trans ((h.2.2 vs ab).trans (rw_column sym zb).symm)))

theorem hs_turn_same (g : Bridge Q Q R) (ka : R k a)
    (xu : R x u) (yv : R y v) (s : Same Q k x y) : Same Q a u v := by
  intro t at'
  obtain ⟨l,lt,_,kl⟩ := g.flip.ray ka at'
  exact (g.edge xu lt).symm.trans ((s l kl).trans (g.edge yv lt))

theorem hs_pair_same (sym : ∀ x y, Q x y → Q y x)
    (h : sc_pair Q H G) (xu : H x u) (yv : H y v) (s : Same Q k u v) :
    Same Q k x y := by
  intro t kt
  obtain ⟨l,tl⟩ := h.2.1.1 t
  have kl := (h.2.1.2.2 tl k).mp (rw_align kt)
  have eq := (rw_same sym).mpr s l (rw_line.mpr kl)
  exact (h.2.2 xu tl).trans (eq.trans (h.2.2 yv tl).symm)

/-- A point in contact with any axial representative has a contact
    on its own line. Only contacts at the chosen mark require a turn. -/
theorem hs_contact_on_line (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ek : Aligned Q e k) (ke : Q k e)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (xk : Q x k) : ∃ u, Aligned Q x u ∧ Q x u := by
  obtain ⟨A,B,m,ea⟩ := (axes ek).resolve_left (fun ok => zero e ((ok e).mpr ke))
  have p := rw_motion_reflect sym axes off m
  obtain ⟨y,yx⟩ := p.2.1.2.1 x
  have ye := ((sc_swap sym p).2.2 yx ea).mpr xk
  obtain ⟨a,V,g,ya,al⟩ := turn y ye
  have live := fun z : Origin Q a => (g.origin ya).mpr z e ye
  obtain ⟨U,W,h,eu⟩ := (axes al).resolve_left
    (fun oa => live (fun t q => zero t ((oa t).mpr q)))
  have pair := rw_motion_reflect sym axes off h
  obtain ⟨t,kt⟩ := pair.2.1.1 k
  have at' := total_aligned_flip ((pair.1.2.2 eu t).mp
    (total_aligned_flip ((pair.2.1.2.2 kt e).mp ek)))
  obtain ⟨l,lt⟩ := g.right t
  have yl := (ir_aligned g ya lt).mpr at'
  have hit := (g.edge ya lt).mpr ((pair.2.2 eu kt).mp (sym _ _ ke))
  obtain ⟨u,lu⟩ := p.1.1 l
  have ux := (p.2.1.2.2 yx u).mp (total_aligned_flip ((p.1.2.2 lu y).mp yl))
  exact ⟨u,total_aligned_flip ux,((sc_swap sym p).2.2 yx lu).mp hit⟩

#print axioms hs_root_commutes
#print axioms hs_turn_same
#print axioms hs_pair_same
#print axioms hs_contact_on_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
