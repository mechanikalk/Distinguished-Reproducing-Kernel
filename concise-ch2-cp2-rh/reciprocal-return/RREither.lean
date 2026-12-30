import RRSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P U T : X → X → Prop}
variable {e o f n u h t x y : X} {K L : X → X → X → Prop}

/-- The observed image agrees with one of the two children.
    No coordinate, sign or target for the return is specified. -/
def RREitherChild (Q T : X → X → Prop) (t x y : X) : Prop :=
  (∀ a, T t a ↔ Q x a) ∨ (∀ a, T t a ↔ Q y a)

/-- At any live parent, the negative root cannot send the parent to
    its complementary child. The two children would then sum to zero. -/
theorem rr_either_at (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (init : RRInitial Q e o n h) (ux : am_mul Q e o u t x)
    (sum : IntrinsicSum Q x y t) (live : ¬ Origin Q t)
    (a : SameViews Q U) (read : RRReads Q e n U)
    (s : SameViews Q T) (base : RRReads Q e h T) :
    RREitherChild Q T t x y ↔ RRNeutral Q U T := by
  have nx := rr_factor w nu ux am_one_left
  have first := rr_transition w sol ee a read s nx
  constructor
  · rintro (left | right)
    · exact (first.mp left).resolve_left (fun blank =>
        live ((am_is_zero w).mpr ((am_zero w nx).mpr (.inr ((am_is_zero w).mp blank)))))
    have given := polar_recover sol ee
    have sym := bare_symmetric given.2.1
    have pair := repeat_paired.mp (views_paired sym s)
    obtain ⟨b,eb⟩ := pair.1.1 e
    have bb := (rr_sign_square w sol ee s eb).mp base
    have by' : am_mul Q e o b t y := am_of pair eb right
    have g := an_group w
    have ub := (rr_square_split w ((rr_initial w pn nu).mp init) bb).resolve_right
      (fun neg => live ((am_is_zero w).mpr (g.single sum (ad_right w g neg ux by' am_zero_left))))
    have undo := (rr_undo_iff w sym ee pn nu).mpr ⟨s,fun d => (eb d).trans (ub d).symm⟩
    exact (rr_neutral_iff given ee a read s).mpr ((undo.2 e).mpr ee)
  · exact fun back => .inl (first.mpr (.inr back))

/-- At every positive input the actual base and its two children exist.
    Among the base witnesses, reaching either child singles out precisely
    the view returning Q for every witness of the input. -/
def RREither (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ n, ro_positive Q e o n →
    ∃ h x y T, RRWeight Q e o n o o h ∧ RRWeight Q e o n e o x ∧
      RRWeight Q e o n o e y ∧ IntrinsicSum Q x y h ∧ ¬ Origin Q h ∧
      SameViews Q T ∧ RRReads Q e h T ∧ RREitherChild Q T h x y ∧
      (∃ U, SameViews Q U ∧ RRReads Q e n U) ∧
      ∀ R, (SameViews Q R ∨ ∀ i j, ¬ R i j) → RRReads Q e h R →
        (RREitherChild Q R h x y ↔ ∀ i j, R i j ↔ T i j) ∧
        ∀ U, (SameViews Q U ∨ ∀ i j, ¬ U i j) → RRReads Q e n U →
          (RREitherChild Q R h x y ↔ RRNeutral Q U R)

theorem rr_either (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e) : RREither Q e o := by
  intro n pn
  obtain ⟨u,h,nu,init⟩ := (rr_signs w sol ee n pn).1
  have pu := cut_inverse w pn nu
  have ru := am_star_axis w (ro_self w pu.1)
  have ph := ro_times w pu pu ((rr_initial w pn nu).mp init)
  have live : ¬ Origin Q h := fun blank => ph.2 ((am_is_zero w).mp blank)
  obtain ⟨v,uv⟩ := (an_group w).reversible.onto u e
  obtain ⟨x,ux,_⟩ := am_total w ru h
  obtain ⟨y,vy,_⟩ := am_total w (az_diff_axis w ru am_unit uv) h
  have sum := ad_right w (an_group w) uv ux vy am_one_left
  have split := rr_native_split w pn nu uv init
  have wh := (split.1 o o h am_refl am_refl).mpr am_refl
  have co : rc_count Q e o o := rc_null am_refl
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨left,right⟩ := split.2 o o h co co wh
  have wx := (left e x oe).mpr ux
  have wy := (right e y oe).mpr vy
  obtain ⟨T,s,step,all⟩ := (rr_selection w sol ee n pn).2.1
  have base := all h wh
  have first := step o o e h x co co oe wh wx
  have contact := ((rr_contact_law w sol ee).2 n pn).1
  refine ⟨h,x,y,T,wh,wx,wy,sum,live,s,base,.inl first,contact.1,?_⟩
  intro R ok rd
  have given := polar_recover sol ee
  obtain ⟨⟨_,bare,ret⟩,_⟩ := polar_local given
  have r := rr_sign_live (bare_symmetric bare) ee s base ok rd
  have test := fun U (a : SameViews Q U) (read : RRReads Q e n U) =>
    rr_either_at w sol ee pn nu init ux sum live a read r rd
  refine ⟨⟨?_,fun eq => .inl (fun d => (eq h d).trans (first d))⟩,?_⟩
  · intro child
    obtain ⟨U,a,read⟩ := contact.1
    have hit := (rr_neutral_iff given ee a read r).mp ((test U a read).mp child)
    have back := (rr_either_at w sol ee pn nu init ux sum live a read s base).mp (.inl first)
    exact pencil_cell_unique bare ret r s hit ((rr_neutral_iff given ee a read s).mp back)
  · exact fun U u read => test U (contact.2.1 U u read) read

#print axioms RREitherChild
#print axioms rr_either_at
#print axioms RREither
#print axioms rr_either

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
