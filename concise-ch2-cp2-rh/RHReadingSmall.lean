import RHContactRadial
import RHContactUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R : X → X → Prop}
variable {e f t x y z : X}

/-- If the two contacts at the marks already determine every row,
    a point missing both marks and the predecessor of the corner is blank.
    The proof only excludes possible contacts. It never decides a bit. -/
theorem reading_small (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (xy : R x y) (ye : Q y e) (yf : Q y f)
    (bits : ∀ a b, (Q a e ↔ Q b e) → (Q a f ↔ Q b f) → SameRow Q a b)
    (ze : ¬ Q z e) (zf : ¬ Q z f) (zx : ¬ Q z x) : Origin Q z := by
  have pos {P S : Prop} (p : P) (s : S) : P ↔ S := ⟨fun _ => s,fun _ => p⟩
  have neg {P S : Prop} (p : ¬ P) (s : ¬ S) : P ↔ S :=
    ⟨fun h => (p h).elim,fun h => (s h).elim⟩
  have ff := (rot.1.edge fe fe).mpr loop
  have off := rot.2 f e fe f am_unit
  obtain ⟨v,zv⟩ := rot.1.left z
  have ve : ¬ Q v e := fun h => zf ((rot.1.edge zv fe).mpr h)
  have vf : ¬ Q v f := by
    intro h
    have same := bits v f (neg ve off) (pos h ff)
    exact zx ((rot.1.edge zv xy).mpr ((same y).mpr (sym _ _ yf)))
  have zz := rot.2 z v zv z am_unit
  have nz : ¬ Q z z := fun h =>
    zz ((rw_column sym (bits z v (neg ze ve) (neg zf vf))).mp h)
  -- A contact of z cannot be e, f or z. It must therefore agree with y
  -- whenever excluding that agreement suffices for a contradiction.
  have touch (u : X) (zu : Q z u) (no : SameRow Q u y → False) : False := by
    have ue : ¬ Q u e := by
      intro h
      have uf : ¬ Q u f := fun k => no (bits u y (pos h ye) (pos k yf))
      exact ze ((rw_column sym (bits u e (pos h loop) (neg uf (fun k => off (sym _ _ k))))).mp zu)
    have uf : ¬ Q u f := fun k =>
      zf ((rw_column sym (bits u f (neg ue off) (pos k ff))).mp zu)
    exact nz ((rw_column sym (bits u z (neg ue ze) (neg uf zf))).mp zu)
  have along : Aligned Q z x := by
    apply rw_align
    right
    rintro ⟨u,zu,xu⟩
    exact touch u zu (fun uy => rot.2 x y xy x am_unit ((rw_column sym uy).mp xu))
  intro u zu
  exact touch u zu (fun uy => rot.2 x y xy z along ((rw_column sym uy).mp zu))

/-- A live point missed by both directions would be fixed by every
    paired change. Such a point forces each directional reading to
    reduce to the single contact at its mark. -/
theorem reading_bits (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ez : sx_quiet Q e z) (fz : sx_quiet Q f z) (zt : Q z t) :
    ∀ a b, (Q a e ↔ Q b e) → (Q a f ↔ Q b f) → SameRow Q a b := by
  have outside : ¬ Aligned Q e z := by
    intro along
    obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run along).resolve_left (fun b => b t zt)
    obtain ⟨v,ev⟩ := p.2.1.1 e
    obtain ⟨u,eu,zu⟩ := rw_hit sym (rw_line.mpr ((p.2.1.2.2 ev e).mp am_unit))
      ((p.2.2 h ev).mp loop)
    exact ez u eu zu
  have axis (u : X) (eu : Aligned Q e u) : Origin Q u ∨ SameRow Q e u := by
    rcases contact_reach sym loop run eu with blank|⟨_,_,p,h⟩
    · exact .inl blank
    obtain ⟨v,zv⟩ := p.1.1 z
    have ev := oc_quiet sym p zv ez
    have same := contact_both sym both ((frame_directional sym).mpr
      (fun i ei => ⟨fun k => (ez i ei k).elim,fun k => (ev i ei k).elim⟩))
      fz (oc_quiet sym p zv fz)
    rcases pmv_spread sym (pmv_of p) h with fixed|apart
    · exact .inr fixed
    exact (outside (total_aligned_flip (rw_align (apart z v zv same)))).elim
  intro a b ae af
  refine both a b ?_ ?_
  · intro u eu
    rcases axis u (frame_direction.mp eu) with blank|same
    · exact ⟨fun h => (blank a (sym _ _ h)).elim,fun h => (blank b (sym _ _ h)).elim⟩
    exact (rw_column sym same).symm.trans (ae.trans (rw_column sym same))
  intro u fu
  obtain ⟨v,uv⟩ := rot.1.left u
  rcases axis v ((ir_aligned rot.1 fe uv).mp (frame_direction.mp fu)) with blank|same
  · have zero := (rot.1.origin uv).mpr blank
    exact ⟨fun h => (zero a (sym _ _ h)).elim,fun h => (zero b (sym _ _ h)).elim⟩
  have row : SameRow Q f u := by
    intro i
    obtain ⟨j,ij⟩ := rot.1.left i
    exact (rot.1.edge fe ij).trans ((same j).trans (rot.1.edge uv ij).symm)
  exact (rw_column sym row).symm.trans (af.trans (rw_column sym row))

#print axioms reading_small
#print axioms reading_bits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
