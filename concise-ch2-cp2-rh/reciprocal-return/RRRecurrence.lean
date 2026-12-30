import RRNeighbor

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

variable {C : X → X → Prop} {g l : X}

/-- Successor transport on positive counts. The coefficient b is the
    row observed at one, with no alignment or positivity condition.
    At m = n+1 the factor a is complementary to the reciprocal of m. -/
def RRRecurrence (Q : X → X → Prop) (e o b : X) (C : X → X → Prop) : Prop :=
  (∀ n c, SameRow Q n e → (C n c ↔ SameRow Q c b)) ∧
  (∀ n m v a d c t, rc_count Q e o n → ro_positive Q e o n →
    IntrinsicSum Q n e m → am_mul Q e o m v e → IntrinsicSum Q a v e →
    am_mul Q e o a a d → C n c → (C m t ↔ am_mul Q e o d c t))

/-- The reciprocal square acts on the initial row. -/
def RRScaled (Q : X → X → Prop) (e o b n t : X) : Prop :=
  ∃ u h, am_mul Q e o n u e ∧ am_mul Q e o u u h ∧ am_mul Q e o h b t

theorem rr_scaled_unique (w : rw_marked Q e o f M D P) (pn : ro_positive Q e o n)
    (left : RRScaled Q e o b n c) (right : RRScaled Q e o b n t) :
    SameRow Q c t := by
  obtain ⟨u,h,nu,uu,hb⟩ := left
  obtain ⟨v,g,nv,vv,gb⟩ := right
  have uv := (am_cancel w pn.2 nu nv).mpr am_refl
  exact am_congr w hb gb (am_congr w uu vv uv uv) am_refl

theorem rr_scaled_total (w : rw_marked Q e o f M D P) (pn : ro_positive Q e o n) :
    ∃ c, RRScaled Q e o b n c ∧ ∀ t, RRScaled Q e o b n t → SameRow Q t c := by
  obtain ⟨u,ru,_,_,nu,_⟩ := am_inverse w (am_star_axis w (ro_self w pn.1)) pn.2
  obtain ⟨h,uu,_⟩ := am_total w ru u
  obtain ⟨c,hb,_⟩ := am_total w (am_closed w uu ru) b
  have first : RRScaled Q e o b n c := ⟨u,h,nu,uu,hb⟩
  exact ⟨c,first,fun _ last => rr_scaled_unique w pn last first⟩

theorem rr_scaled_step (w : rw_marked Q e o f M D P) (pn : ro_positive Q e o n)
    (nm : IntrinsicSum Q n e m) (mv : am_mul Q e o m v e) (av : IntrinsicSum Q a v e)
    (aa : am_mul Q e o a a d) (old : RRScaled Q e o b n c) :
    RRScaled Q e o b m t ↔ am_mul Q e o d c t := by
  obtain ⟨u,h,nu,uu,hb⟩ := old
  have pm := ro_rise w pn.1 (ro_unit w) nm
  have ru := ad_axis w uu
  have rv := am_star_axis w (ro_self w (cut_inverse w pm mv).1)
  obtain ⟨g,uv,_⟩ := am_total w ru v
  obtain ⟨r,_,rv1,ruv⟩ := (rr_neighbor w nm nu mv ru rv uv).2
  have ra := (an_group w).cancel (an_swap w rv1) (an_swap w av) am_refl
  have au := am_move w ruv ra am_refl am_refl
  obtain ⟨l,vv,_⟩ := am_total w rv v
  obtain ⟨p,pp,ph⟩ := (rr_advance w au uu uv vv).2.2
  have dh := am_move w ph (am_congr w pp aa am_refl am_refl) am_refl am_refl
  constructor
  · intro term
    obtain ⟨z,dc,_⟩ := am_total w (ad_axis w dh) c
    have other : RRScaled Q e o b m z := ⟨v,l,mv,vv,am_compose w dh hb dc⟩
    exact am_move w dc am_refl am_refl (rr_scaled_unique w pm other term)
  · intro dc
    exact ⟨v,l,mv,vv,am_compose w dh hb dc⟩

/-- Existence with every output name, for an arbitrary initial row. -/
theorem rr_scaled_recurrence (w : rw_marked Q e o f M D P) :
    RRRecurrence Q e o b (RRScaled Q e o b) := by
  constructor
  · intro n c ne
    have pn := ro_pos_transfer w (ro_unit w) (am_rev ne)
    have nu : am_mul Q e o n e e := am_move w am_one_left (am_rev ne) am_refl am_refl
    have first : RRScaled Q e o b n b := ⟨e,e,nu,am_one_left,am_one_left⟩
    exact ⟨fun term => rr_scaled_unique w pn term first,
      fun cb => ⟨e,e,nu,am_one_left,am_move w am_one_left am_refl am_refl (am_rev cb)⟩⟩
  · intro n m v a d c t _ pn nm mv av aa old
    exact rr_scaled_step w pn nm mv av aa old

/-- No inverse, complement, squared factor or starting representative
    needs to be supplied for the induction over positive counts. -/
theorem rr_recurrence_iff (w : rw_marked Q e o f M D P) :
    RRRecurrence Q e o b C ↔ ∀ n c, rc_count Q e o n → ro_positive Q e o n →
      (C n c ↔ RRScaled Q e o b n c) := by
  have model := rr_scaled_recurrence (b:=b) w
  constructor
  · intro recurs n c cn pn
    obtain ⟨k,ck,kn⟩ := (rc_cases cn).resolve_left pn.2
    refine rc_induct ck (fun i => ∀ m, IntrinsicSum Q i e m → ∀ t,
      C m t ↔ RRScaled Q e o b m t) ?_ ?_ n kn c
    · intro i io m im t
      have me := am_rev ((rc_add_zero w io).mp (an_swap w im))
      exact (recurs.1 m t me).trans (model.1 m t me).symm
    · intro i j ci ih ij m jm t
      have pj := ro_rise w (roc_nonnegative w ci) (ro_unit w) ij
      have pm := ro_rise w pj.1 (ro_unit w) jm
      obtain ⟨s,old,_⟩ := rr_scaled_total (b:=b) w pj
      obtain ⟨v,rv,_,_,mv,_⟩ := am_inverse w (am_star_axis w (ro_self w pm.1)) pm.2
      obtain ⟨a,va⟩ := (an_group w).reversible.onto v e
      obtain ⟨d,aa,_⟩ := am_total w (az_diff_axis w rv am_unit va) a
      have av := an_swap w va
      have cs := (ih j ij s).mpr old
      exact (recurs.2 j m v a d s t (rc_succ ci ij) pj jm mv av aa cs).trans
        (rr_scaled_step w pj jm mv av aa old).symm
  · intro eq
    constructor
    · intro n c ne
      have pn := ro_pos_transfer w (ro_unit w) (am_rev ne)
      have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      have on' := (ag_rows w am_refl am_refl (am_rev ne)).mp oe
      exact (eq n c (rc_succ (rc_null am_refl) on') pn).trans (model.1 n c ne)
    · intro n m v a d c t cn pn nm mv av aa old
      have pm := ro_rise w pn.1 (ro_unit w) nm
      exact (eq m t (rc_succ cn nm) pm).trans
        (rr_scaled_step w pn nm mv av aa ((eq n c cn pn).mp old))

theorem rr_scaled_unit (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e) :
    RRScaled Q e o e n c ↔ am_mul Q e o u u c := by
  constructor
  · rintro ⟨v,h,nv,vv,he⟩
    have vu := (am_cancel w pn.2 nv nu).mpr am_refl
    have hc := am_congr w (am_one_right w (ad_axis w he)) he am_refl am_refl
    exact am_move w vv vu vu hc
  · intro uu
    exact ⟨u,c,nu,uu,am_one_right w (am_closed w uu (ad_axis w uu))⟩

/-- Unit initialization characterizes the reciprocal self-pairing
    across all positive counts. No values are imposed elsewhere. -/
theorem rr_recurrence_unit (w : rw_marked Q e o f M D P) :
    RRRecurrence Q e o e C ↔ ∀ n u c, rc_count Q e o n → ro_positive Q e o n →
      am_mul Q e o n u e → (C n c ↔ am_mul Q e o u u c) := by
  apply Iff.trans (rr_recurrence_iff w)
  constructor
  · intro H n u c cn pn nu
    exact (H n c cn pn).trans (rr_scaled_unit w pn nu)
  · intro H n c cn pn
    obtain ⟨u,_,_,_,nu,_⟩ := am_inverse w (am_star_axis w (ro_self w pn.1)) pn.2
    exact (H n u c cn pn nu).trans (rr_scaled_unit w pn nu).symm

def RRRecurrenceLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ b, RRRecurrence Q e o b (RRScaled Q e o b) ∧
    ∀ n, ro_positive Q e o n → ∃ c, RRScaled Q e o b n c ∧
      ∀ t, RRScaled Q e o b n t → SameRow Q t c) ∧
  (∀ b C, RRRecurrence Q e o b C ↔ ∀ n c, rc_count Q e o n → ro_positive Q e o n →
    (C n c ↔ RRScaled Q e o b n c)) ∧
  (∀ C, RRRecurrence Q e o e C ↔ ∀ n u c, rc_count Q e o n → ro_positive Q e o n →
    am_mul Q e o n u e → (C n c ↔ am_mul Q e o u u c))

theorem rr_recurrence_laws (w : rw_marked Q e o f M D P) : RRRecurrenceLaws Q e o :=
  ⟨fun _ => ⟨rr_scaled_recurrence w,fun _ pn => rr_scaled_total w pn⟩,
    fun _ _ => rr_recurrence_iff w,fun _ => rr_recurrence_unit w⟩

#print axioms RRRecurrence
#print axioms RRScaled
#print axioms rr_scaled_unique
#print axioms rr_scaled_total
#print axioms rr_scaled_step
#print axioms rr_scaled_recurrence
#print axioms rr_recurrence_iff
#print axioms rr_scaled_unit
#print axioms rr_recurrence_unit
#print axioms RRRecurrenceLaws
#print axioms rr_recurrence_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
