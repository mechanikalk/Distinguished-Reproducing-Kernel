import RRWeights
import RRContact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {K L : X → X → X → Prop}

/-- At three, the other successor in the very same arithmetic graph also
    determines a unique view, already from its first transition. That view
    fails to return Q for every admissible witness of the input. -/
def RRSecond (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ x n u v h y S, IntrinsicSum Q e e x ∧ IntrinsicSum Q x e n ∧
    rc_count Q e o n ∧ ro_positive Q e o n ∧ am_mul Q e o n u e ∧
    IntrinsicSum Q u v e ∧ ¬ SameRow Q u v ∧ ro_positive Q e o v ∧
    RRWeight Q e o n o o h ∧ RRWeight Q e o n o e y ∧ ro_positive Q e o y ∧
    SameViews Q S ∧ (∀ a, S e a ↔ Q v a) ∧ ¬ S n e ∧ RRContact Q e n ∧
    (∀ U, SameViews Q U → RRReads Q e n U → ¬ RRNeutral Q U S) ∧
    (∀ k j m t z, rc_count Q e o k → rc_count Q e o j → IntrinsicSum Q j e m →
      RRWeight Q e o n k j t → RRWeight Q e o n k m z → ∀ a, S t a ↔ Q z a) ∧
    ∀ R, SameViews Q R → (∀ a, R h a ↔ Q y a) → ∀ i j, R i j ↔ S i j

theorem rr_second (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) : RRSecond Q e o := by
  obtain ⟨x,n,u,v,h,_,_,_,_,two,three,cn,pn,nu,uv,pu,pv,diff,uu,_⟩ := rr_axis_witness w
  have given := polar_recover sol ee
  obtain ⟨⟨_,bare,ret⟩,rows⟩ := polar_local given
  have sym := bare_symmetric bare
  have rv := am_star_axis w (ro_self w pv.1)
  obtain ⟨H,G,p,ev,_⟩ := (am_one_right w rv).resolve_left (fun z => pv.2 z.2)
  obtain ⟨S,s,row,_⟩ := views_table sym (repeat_paired.mpr (am_exact w p))
  have es := row e v ev
  have act : ∀ t z, am_mul Q e o v t z → ∀ a, S t a ↔ Q z a := by
    intro t z vz
    have pair := repeat_paired.mp (views_paired sym s)
    obtain ⟨d,td⟩ := pair.1.1 t
    have vd : am_mul Q e o v t d := am_of pair es td
    have dz := am_congr w vd vz am_refl am_refl
    exact fun a => (td a).trans (dz a)
  have no : ¬ S n e := by
    intro yes
    have undo : RRUndo Q e n S := (rr_undo_hit sym ee (ad_axis w nu)).mpr ⟨.inl s,yes⟩
    exact diff (fun a => (rr_undo_unit w sym ee pn nu undo a).symm.trans (es a))
  have split := rr_native_split w pn nu uv ((rr_initial w pn nu).mpr uu)
  have wt := (split.1 o o h am_refl am_refl).mpr am_refl
  have co : rc_count Q e o o := rc_null am_refl
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨y,vy,_⟩ := am_total w rv h
  have wy := ((split.2 o o h co co wt).2 e y oe).mpr vy
  have py := ro_times w pv (ro_times w pu pu uu) vy
  have contact := ((rr_contact_law w sol ee).2 n pn).1
  refine ⟨x,n,u,v,h,y,S,two,three,cn,pn,nu,uv,diff,pv,wt,wy,py,s,es,no,contact,?_,?_,?_⟩
  · exact fun _ ok read back => no ((rr_neutral_iff given ee ok read s).mp back)
  · intro k j m t z ck cj jm term child
    exact act t z (((split.2 k j t ck cj term).2 m z jm).mp child)
  · intro R r ry
    obtain ⟨a,ya⟩ := (rows y).resolve_right
      (fun miss => py.2 ((am_is_zero w).mp (fun i yi => miss ⟨i,yi⟩)))
    exact pencil_cell_unique bare ret r s ((ry a).mpr ya) ((act h y vy a).mpr ya)

#print axioms RRSecond
#print axioms rr_second

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
