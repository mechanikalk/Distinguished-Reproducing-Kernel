import RRCross

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- The difference test uses the successor gap and multiplication only.
    No prescribed square, diagonal, kernel or moment family occurs here. -/
def RRGap (Q : X → X → Prop) (e o u v c : X) : Prop :=
  ∃ g z, IntrinsicSum Q v g u ∧ am_mul Q e o c v z ∧ am_mul Q e o g u z

/-- Transfer a product through one of its factors. -/
theorem rr_factor (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y)
    (cx : am_mul Q e o c x z) : am_mul Q e o a y z := by
  obtain ⟨t,ay,_⟩ := am_total w (ad_axis w ab) y
  exact am_move w ay am_refl am_refl (am_rev (am_assoc w ab bx cx ay))

/-- The successor, reciprocals, and their product determine the gap
    and the factor that transports one reciprocal to the next. -/
theorem rr_neighbor (w : rw_marked Q e o f M D P)
    (nm : IntrinsicSum Q n e m) (nu : am_mul Q e o n u e)
    (mv : am_mul Q e o m v e) (ru : Aligned Q e u) (rv : Aligned Q e v)
    (uv : am_mul Q e o u v g) :
    IntrinsicSum Q v g u ∧ ∃ a, am_mul Q e o n v a ∧
      IntrinsicSum Q a v e ∧ am_mul Q e o a u v := by
  obtain ⟨a,na,_⟩ := am_total w (ad_axis w nu) v
  have av := ad_right w (an_group w) nm na am_one_left mv
  have ua := rr_factor w (aq_comm w nu ru) na am_one_left
  exact ⟨ag_distrib w av ua uv (am_one_right w ru),a,na,av,
    aq_comm w ua (am_closed w na rv)⟩

/-- The raw difference test and the all-column comparison coincide
    for the successor pair. -/
theorem rr_gap_iff (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (su : am_star Q e o u u) (rv : Aligned Q e v)
    (uv : am_mul Q e o u v g) (vu : IntrinsicSum Q v g u) :
    RRGap Q e o u v c ↔ RRThrough Q e o K L u v c := by
  have mix := hs_pair_product w su (aq_comm w uv rv)
  have test := rr_through_unit (c := c) w kc lc (am_star_axis w su) rv mix
  constructor
  · rintro ⟨d,z,vd,cv,du⟩
    exact test.mpr ⟨z,cv,am_move w du ((an_group w).cancel vd vu am_refl) am_refl am_refl⟩
  · intro all
    obtain ⟨z,cv,gu⟩ := test.mp all
    exact ⟨g,z,vu,cv,gu⟩

/-- Each factor moves once. The intermediate entry is the mixed
    observation, and moving both factors gives the next diagonal. -/
theorem rr_advance (w : rw_marked Q e o f M D P)
    (au : am_mul Q e o a u v) (uu : am_mul Q e o u u h)
    (uv : am_mul Q e o u v g) (vv : am_mul Q e o v v l) :
    am_mul Q e o a h g ∧ am_mul Q e o a g l ∧
    ∃ d, am_mul Q e o a a d ∧ am_mul Q e o d h l := by
  have ah := rr_factor w au uu (aq_comm w uv (ad_axis w vv))
  have ag := rr_factor w au uv vv
  obtain ⟨d,aa,_⟩ := am_total w (ad_axis w au) a
  exact ⟨ah,ag,d,aa,am_compose w aa ah ag⟩

/-- Four descriptions of the same coefficient, with every choice of
    output name allowed. The last statement also tests any live scalar. -/
def RRRecovery (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (u v h : X) : Prop :=
  ∀ c, (RRGap Q e o u v c ↔ SameRow Q c h) ∧
    (RRThrough Q e o K L u v c ↔ SameRow Q c h) ∧
    (hs_decode Q e K L u u c ↔ SameRow Q c h) ∧
    (am_mul Q e o u u c ↔ SameRow Q c h) ∧
    ∀ x, Aligned Q e x → ¬ SameRow Q x o →
      (RRThrough Q e o K L u x c ↔ SameRow Q c h)

theorem rr_recovery (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (su : am_star Q e o u u) (rv : Aligned Q e v) (nv : ¬ SameRow Q v o)
    (uv : am_mul Q e o u v g) (vu : IntrinsicSum Q v g u) (uu : am_mul Q e o u u h) :
    RRRecovery Q e o K L u v h := by
  intro c
  have same : am_mul Q e o u u c ↔ SameRow Q c h :=
    ⟨fun uc => am_congr w uc uu am_refl am_refl,
     fun ch => am_move w uu am_refl am_refl (am_rev ch)⟩
  have test := (rr_through_iff w kc lc su rv nv).trans same
  exact ⟨(rr_gap_iff w kc lc su rv uv vu).trans test,test,
    (rr_diagonal w kc lc su).trans same,same,
    fun _ rx nx => (rr_through_iff w kc lc su rx nx).trans same⟩

#print axioms RRGap
#print axioms rr_factor
#print axioms rr_neighbor
#print axioms rr_gap_iff
#print axioms rr_advance
#print axioms RRRecovery
#print axioms rr_recovery

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
