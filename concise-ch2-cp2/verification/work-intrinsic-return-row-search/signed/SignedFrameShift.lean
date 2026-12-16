import SignedRootCorner
import SignedCrossRoots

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

/-- On the e line, the f tests are empty. This needs the perpendicular
    motion and the paired action, but no arithmetic or cyclic paths. -/
theorem hs_axis_quiet (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (ex : Aligned Q e x) : sx_quiet Q f x := by
  rcases axes ex with ox|⟨H,J,p,ex'⟩
  · exact fun t _ h => zero t ((ox t).mpr h)
  exact oc_quiet sym (rw_motion_reflect sym axes off p) ex'
    (fun t ft et => rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))

/-- Derive the corresponding split on the other axis by transport. -/
theorem hs_axis_split (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (u : X) :
    (∃ t, Radial Q e t ∧ Q u t) ∨ sx_quiet Q e u := by
  obtain ⟨b,bu⟩ := rot.1.right u
  rcases cover b with ⟨t,ft,bt⟩|eb
  · obtain ⟨v,tv,_,ev⟩ := rot.1.ray fe ft
    exact .inl ⟨v,ev,(rot.1.edge bu tv).mp bt⟩
  exact .inr (rr_quiet rot.1 fe bu (hs_axis_quiet sym rot fe zero axes off eb))

/-- Match the chosen axial contact to a preimage of the origin under
    the slide. Saturation ensures that the origin itself is fixed. -/
theorem hs_match_slide (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ A B, sc_pair Q A B ∧ A o o ∧ Chain A N k o := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt))
  obtain ⟨H,J,p,ek'⟩ := (axes ek).resolve_left (fun ok => zero e ((ok e).mpr ke))
  have live : ¬ SameRow Q o n := by
    intro onrow
    have eo := pmx_row sym (pmx_of slide.toParallel) oe no onrow
    exact ne (fun t h => zero t ((eo t).mp h))
  obtain ⟨U,V,m,en'⟩ := (axes en).resolve_left live
  have ab := sc_join (rb_shift_back (rw_motion_reflect sym axes off p))
    (rw_motion_reflect sym axes off m)
  obtain ⟨A,pair,sat⟩ := ge_saturate ab
  obtain ⟨v,ov⟩ := ab.1.1 o
  have zv := (sc_origin ab ov).mp zero
  have vo : SameRow Q v o := fun t => ⟨fun q => (zv t q).elim,fun q => (zero t q).elim⟩
  exact ⟨A,_,pair,sat _ _ _ ov vo,n,sat _ _ _ ⟨e,ek',en'⟩ (fun _ => Iff.rfl),no⟩

/-- A slide need not itself be the old shift. Precompose it with the
    paired line motion matching the axial contact to the incoming row. -/
theorem hs_access_step (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (line : ∀ u, Aligned Q e u → sx_quiet Q f u)
    (cuts : ∀ u, (∃ t, Radial Q e t ∧ Q u t) ∨ sx_quiet Q e u)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ M, pmx_map Q M ∧ M o e ∧ rw_step Q e f M := by
  obtain ⟨A,B,p,oo,ko⟩ := hs_match_slide sym zero slide oe axes off cover ek ke
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have s := sx_graph sym zero ne
  have m := chain_parallel (parallel_under s.reverse (sc_link sym s p).parallel) slide.toParallel
  refine ⟨Chain A N,pmx_of m,⟨o,oo,oe⟩,?_⟩
  intro x u xu
  rcases cuts u with hit|quiet
  · exact .inl hit
  have uo : Same Q e u o := fun t et =>
    ⟨fun h => (quiet t et h).elim,fun h => (zero t h).elim⟩
  have xe := ((m.compare ne xu ko).mpr uo e (.inl rfl)).mpr ke
  refine .inr ⟨xe,?_⟩
  rcases cover u with ⟨t,ft,ut⟩|eu
  · obtain ⟨a,V,d,xa,ea⟩ := turn x xe
    exact .inr ⟨t,a,V,ft,ut,d,xa,ea⟩
  obtain ⟨y,xy,yu⟩ := xu
  have qu := line u eu
  have ey := (cover y).resolve_left (fun ⟨t,ft,yt⟩ => qu t ft ((slide.along yu t ft).mp yt))
  exact .inl ((p.1.2.2 xy e).mpr ey)

theorem hs_rebuild_step (sym : ∀ x y, Q x y → Q y x)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (off : ¬ ∀ y, Aligned Q e y)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (ek : Aligned Q e k) (ke : Q k e) :
    ∃ M, pmx_map Q M ∧ M o e ∧ rw_step Q e f M := by
  exact hs_access_step sym zero slide oe axes off cover turn
    (fun _ => hs_axis_quiet sym rot fe zero axes off)
    (hs_axis_split sym rot fe zero axes off cover) ek ke

/-- The old shift and the entire path grid can be constructed together.
    This direction never uses a marked chart or a scalar theorem. -/
theorem hs_frame_restore (frame : hs_frame_input Q e o f R N) :
    ∃ M P, il_raw Q e o f M P := by
  obtain ⟨⟨sym,zero,level,rot,fe,slide,oe,cover,turn⟩,closed⟩ := frame
  have contact : ∃ k, Aligned Q e k ∧ Q k e := by
    rcases level with ee|⟨n,no,ne⟩
    · exact ⟨e,rw_align (.inl rfl),ee⟩
    exact ⟨n,(cover n).resolve_left (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt)),ne⟩
  obtain ⟨k,ek,ke⟩ := contact
  have quiet : sx_quiet Q e f := fun t et => hs_perp_line rot fe (rw_align et)
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z k (sym _ _ ke)
  have off := ge_off sym nf quiet
  have ne : ¬ Origin Q e := fun z => z k (sym _ _ ke)
  have roots := (hs_closure_iff sym rot fe zero slide oe off ne).mp closed
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_pencil_axes zero roots al
  obtain ⟨M,m,me,step⟩ := hs_rebuild_step sym rot fe zero slide oe axes off cover turn ek ke
  have phase := hs_phase_forced sym rot fe zero slide oe axes off ek ke cover turn roots
  obtain ⟨P,grid⟩ := hs_pencil_grid sym rot fe zero slide oe off phase roots
  exact ⟨M,P,sym,m,me,quiet,nf,step,grid⟩

#print axioms hs_axis_quiet
#print axioms hs_axis_split
#print axioms hs_match_slide
#print axioms hs_access_step
#print axioms hs_rebuild_step
#print axioms hs_frame_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
