import RHProjectorReturn
import RHDefectDensity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- Compare the two actual orders on every homogeneous input. -/
def ProjectorsCommute (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) :=
  ∀ U V W, Chain (Projector Q e o sign A) (Projector Q e o sign B) U V →
    Chain (Projector Q e o sign B) (Projector Q e o sign A) U W →
    SameRow Q V.1 W.1 ∧ SameRow Q V.2 W.2

theorem bracket_zero (w : rw_marked Q e o f M D P)
    (comm : ProjectorsCommute Q e o sign A B)
    (h : ProjectorBracket Q e o sign A B U V) :
    SameRow Q V.1 o ∧ SameRow Q V.2 o := by
  obtain ⟨C,E,p,q,ev,ev'⟩ := h
  obtain ⟨eq,eq'⟩ := comm _ _ _ q p
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  exact ⟨g.cancel ev (zero E.1).2 (am_rev eq),g.cancel ev' (zero E.2).2 (am_rev eq')⟩

theorem commuting_trace_zero (w : rw_marked Q e o f M D P)
    (comm : ProjectorsCommute Q e o sign A B)
    (tr : CarrierTrace Q e o f (Chain (ProjectorBracket Q e o sign A B)
      (ProjectorBracket Q e o sign A B)) t) : SameRow Q t o := by
  obtain ⟨U,V,W,_,_,_,⟨_,_,u⟩,⟨_,_,v⟩,⟨_,_,z⟩,_,ve,wf,bc,ul⟩ := tr
  have eq := (bracket_zero w comm u).1
  have vb := ap_unique w (ap_compat w ve (bracket_zero w comm v).2 am_refl am_refl) (ap_zero w e)
  have wc := ap_unique w (ap_compat w wf (bracket_zero w comm z).2 am_refl am_refl) (ap_zero w f)
  have g := an_group w
  have zero := (g.reversible.toProbeSum.zero g.origin o).1
  have lo := g.single ((ag_rows w vb wc am_refl).mp bc) zero
  exact g.single ((ag_rows w eq lo am_refl).mp ul) zero

theorem orthogonal_product (w : rw_marked Q e o f M D P)
    (h : hs_form Q e o sign A B o)
    (p : Chain (Projector Q e o sign A) (Projector Q e o sign B) U V) :
    SameRow Q V.1 o ∧ SameRow Q V.2 o := by
  obtain ⟨C,⟨_,_,_,_,_,_,_,ia⟩,q⟩ := p
  have cb := hs_first w h ia.1 ia.2 (am_zero_right w (ad_axis w ia.1))
  obtain ⟨_,_,_,_,nd,b,ld,lb⟩ := q
  have z := ((am_zero w ld).mp (hs_unique w b cb)).resolve_right nd
  exact ⟨(am_zero w lb.1).mpr (.inl z),(am_zero w lb.2).mpr (.inl z)⟩

theorem orthogonal_commute (w : rw_marked Q e o f M D P)
    (h : hs_form Q e o sign A B o) : ProjectorsCommute Q e o sign A B := by
  intro U V W p q
  obtain ⟨a,b⟩ := orthogonal_product w h p
  obtain ⟨c,d⟩ := orthogonal_product w (A:=B) (B:=A) (hs_swap w h am_star_zero) q
  exact ⟨am_trans a (am_rev c),am_trans b (am_rev d)⟩

theorem equal_line_commute (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (col : SamePolar Q e o sign A.1 A.2 B.1 B.2) : ProjectorsCommute Q e o sign A B := by
  obtain ⟨_,ni,ia⟩ := (polar_row_iff w ra rb).mp col
  have same {U V : X × X} : Projector Q e o sign A U V ↔ Projector Q e o sign B U V :=
    projector_descent w (A:=U) (B:=V) (Z:=A) (U:=B) ia ni
  rintro U V W ⟨C,p,q⟩ ⟨E,r,s⟩
  obtain ⟨a,b⟩ := projector_single w (same.mpr q) (projector_idempotent w p)
  obtain ⟨g,h⟩ := projector_single w p (same.mpr r)
  obtain ⟨j,k⟩ := projector_single w (projector_idempotent w (same.mpr r)) s
  exact ⟨am_trans a (am_trans g j),am_trans b (am_trans h k)⟩

/-- Both alternatives are necessary for unrestricted compact inputs. -/
theorem compact_commute (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o true A.1 A.2 B.1 B.2 q a) :
    (ProjectorsCommute Q e o true A B ↔ BracketSpread Q e o f true A B o) ∧
    (BracketSpread Q e o f true A B o ↔ hs_form Q e o true A B o ∨ q = o) := by
  have law := bracket_spread (A:=A) (B:=B) (k:=o) w pin read
  obtain ⟨⟨_,_,_,_,_,_,aa,bb,_,_,_,_,_,_⟩,_⟩ := (gram_read (A₁:=A) (A₂:=B) w).mp read
  have direct : BracketSpread Q e o f true A B o → hs_form Q e o true A B o ∨ q = o := by
    intro h
    obtain ⟨r,p,sg⟩ := law.mp h
    exact ((am_zero w p).mp (show SameRow Q r o from sg)).imp (hs_incident w read).mp
      (fun z => pin (rw_exact pin (am_null w)) z)
  have back : hs_form Q e o true A B o ∨ q = o → ProjectorsCommute Q e o true A B :=
    fun h => h.elim (orthogonal_commute w) (fun z => equal_line_commute w
      (hs_args w aa).1 (hs_args w bb).1 ((exact_column_iff w pin read).mp z))
  have van : ProjectorsCommute Q e o true A B → BracketSpread Q e o f true A B o := by
    intro comm
    obtain ⟨_,⟨t,l,v,tr,_,_,_⟩,_⟩ := bracket_reading (A:=A) (B:=B) w pin read
    have z := commuting_trace_zero w comm tr
    have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    exact ⟨t,o,o,tr,am_refl,oo,(ag_rows w am_refl z am_refl).mpr oo⟩
  exact ⟨⟨van,fun h => back (direct h)⟩,⟨direct,fun h => van (back h)⟩⟩

#print axioms ProjectorsCommute
#print axioms bracket_zero
#print axioms commuting_trace_zero
#print axioms orthogonal_product
#print axioms orthogonal_commute
#print axioms equal_line_commute
#print axioms compact_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
