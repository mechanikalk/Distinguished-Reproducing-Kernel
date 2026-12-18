import RHAffineScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}


variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live



omit live in
/-- A difference ending at a blank lies on a unit direction.
    At either end of a generating edge, projecting a pair whose
    first point is blank puts the second on the projecting axis. -/
theorem affine_cover_difference (zero : Origin Q o) (yt : Q y t)
    (l : ActiveLink Q x y d o) : ∃ e, Q e e ∧ Contact.A Q e d := by
  let F := fun a b => Origin Q a → ∃ e, Q e e ∧ Contact.A Q e b
  have same : F y x ↔ F o d := by
    apply projection_flip l
    intro e ee f i fi off k r s p q act rs _ eq _ sq
    refine ⟨fun _ _ => ⟨e,ee,eq⟩,fun _ zr => ?_⟩
    have er : Contact.A Q e r := .inr (fun ⟨u,_,ru⟩ => zr u ru)
    have row := bare_project bare ee fi off act rs er eq sq
    exact ⟨e,ee,views_replace eq (am_rev row)⟩
  exact same.mp (fun zy => (zy t yt).elim) zero

/-- One live opposite is enough to cover the whole space.
    Write x as the difference of x minus k and the opposite of k. -/
theorem affine_cover_all (zero : Origin Q o) (kt : Q k t) (ni : Q n i)
    (opp : ActiveLink Q o k n o) (x : X) :
    ∃ e, Q e e ∧ Contact.A Q e x := by
  obtain ⟨d,l⟩ := projection_difference bare zero kt x
  have hit : ∃ a b, Q a b := ⟨k,t,kt⟩
  apply affine_cover_difference bare zero ni (x:=d)
  apply affine_end bare zero ni
  intro no
  apply affine_exchange bare live hit l
  intro xd
  exact affine_exchange bare live hit (active_join (projection_flip xd) opp) no

/-- Under the two entry equations, deciding support on the unit
    directions and deciding it on the whole space are equivalent.
    No comparison between two different directions is used as input. -/
theorem affine_status (hit : ∃ i j, Q i j) :
    (∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨ ∃ t, Q x t) ↔
    (∀ x, Origin Q x ∨ ∃ t, Q x t) := by
  refine ⟨?_,fun all _ x _ _ => all x⟩
  intro axes x
  obtain ⟨k,t,kt⟩ := hit
  obtain ⟨o,_,_,zero,_⟩ := (bare k k t).mp kt
  obtain ⟨n,opp,nz,_⟩ := projection_opposite bare zero kt
  obtain ⟨e,ee,en⟩ := affine_cover_difference bare zero kt opp
  obtain ⟨i,ni⟩ := (axes e n ee en).resolve_left nz
  obtain ⟨j,jj,jx⟩ := affine_cover_all bare live zero kt ni opp x
  exact axes j x jj jx

/-- At a blank subtrahend subtraction is the original row.
    Here arbitrary names of the two blanks are allowed. -/
theorem affine_blank (ee : Q e e) (ex : Contact.A Q e x) (xy : Contact.Row Q x y)
    (zero : Origin Q o) (blank : Origin Q w) : ActiveLink Q x o y w := by
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  exact fun _ good => good e ee f f ff off e x o y w (fun no => no e (.inl am_refl) ee)
    (fun t ft => ⟨fun xt => (pencil_quiet bare live ee back ex t ft xt).elim,
      fun ot => (zero t ot).elim⟩)
    (views_replace ex xy) (.inr (fun ⟨i,_,wi⟩ => blank i wi))
    (fun t _ => xy t)
    (fun t _ => ⟨fun ot => (zero t ot).elim,fun wt => (blank t wt).elim⟩)

variable (hit : ∃ i j, Q i j) (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include hit total

theorem affine_cover (x : X) : ∃ e, Q e e ∧ Contact.A Q e x := by
  rcases total x with zero|⟨t,xt⟩
  · obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
    exact ⟨e,ee,.inr (fun ⟨i,_,xi⟩ => zero i xi)⟩
  obtain ⟨e,ee,dir⟩ := pencil_cover bare live xt
  exact ⟨e,ee,(dir x).mpr (.inl am_refl)⟩

theorem affine_difference (zero : Origin Q o) (x y : X) :
    ∃ d, ActiveLink Q x y d o := by
  rcases total y with blank|⟨t,yt⟩
  · obtain ⟨_,ee,ex⟩ := affine_cover bare live hit total x
    exact ⟨x,affine_blank bare live ee ex am_refl blank zero⟩
  exact projection_difference bare zero yt x

/-- With support settled, double negation may be removed from
    links on arbitrary pairs, including four blank endpoints. -/
theorem affine_exact (nn : ¬ ¬ ActiveLink Q a b c d) : ActiveLink Q a b c d := by
  obtain ⟨i,j,ij⟩ := hit
  have someHit : ∃ a b, Q a b := ⟨i,j,ij⟩
  obtain ⟨o,_,_,zero,_⟩ := (bare i i j).mp ij
  have go {r s u v h : X} (sh : Q s h) (weak : ¬ ¬ ActiveLink Q r s u v) :
      ActiveLink Q r s u v := by
    obtain ⟨_,l⟩ := projection_difference bare zero sh r
    obtain ⟨_,g⟩ := affine_difference bare live someHit total zero u v
    have cmp := projection_compare bare zero zero sh l g
    exact cmp.mpr (stable_row bare (fun no => weak (fun t => no (cmp.mp t))))
  rcases total b with zb|⟨_,bt⟩
  · rcases total d with zd|⟨_,dt⟩
    · obtain ⟨_,ee,ea⟩ := affine_cover bare live someHit total a
      have bd : Contact.Row Q b d :=
        fun i => ⟨fun bi => (zb i bi).elim,fun di => (zd i di).elim⟩
      have ac := stable_row bare (x:=a) (y:=c) (fun no =>
        nn (fun l => no (stable_cancel bare (projection_flip l) bd)))
      exact affine_blank bare live ee ea ac zb zd
    exact active_rev (go dt (fun no => nn (fun l => no (active_rev l))))
  exact go bt nn

theorem affine_interchange (l : ActiveLink Q a b c d) : ActiveLink Q a c b d :=
  affine_exact bare live hit total (affine_exchange bare live hit l)

#print axioms affine_cover_difference
#print axioms affine_cover_all
#print axioms affine_status
#print axioms affine_blank
#print axioms affine_cover
#print axioms affine_difference
#print axioms affine_exact
#print axioms affine_interchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
