import RHStepForward

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


theorem step_cross (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : StepForward Q e f N) (ow : N o w)
    (we : Q w e) (qe : Q q e) (qv : Q q v)
    (ez : sx_quiet Q e z) (same : Same Q f z q) : ∃ y, N z y ∧ Q y v := by
  obtain ⟨y,zy⟩ := m.1 z
  have zo : Same Q e z o := fun t et =>
    ⟨fun h => (ez t et h).elim,fun h => (zero t h).elim⟩
  have yw := m.2.1 loop (fun t _ => zero t) zy ow zo
  have wq := rb_shift_meet sym we qe
  have yq := both y q
    ((frame_directional sym).mpr (fun t et => (yw t et).trans (wq t et)))
    ((frame_directional sym).mpr (fun t ft => (m.2.2 zy t ft).symm.trans (same t ft)))
  exact ⟨y,zy,(yq v).mpr qv⟩

/-- Move a comparison to w, where the forward test is available.
    A common contact then identifies the output row. Only row
    cancellation is used to return to the input. -/
theorem step_block (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (m : StepForward Q e f N) (ow : N o w)
    (cancel : ∀ {x y u v}, N x u → N y v → Contact.Row Q u v → Contact.Row Q x y)
    (scale : ∀ x, sx_quiet Q f x → ¬ Origin Q x → ∃ H G, sc_pair Q H G ∧ H x w)
    (we : Q w e) (fw : sx_quiet Q f w) (fv : sx_quiet Q f v)
    (wv : Q w v) (zy : N z y) (yv : Q y v) (bv : Q b v)
    (p : sc_pair Q H G) (bz : H b z) : False := by
  obtain ⟨a,wa⟩ := p.1.1 w
  have fa := oc_quiet sym p wa fw
  have za := hs_pair_same sym (rb_shift_back p) bz wa (rb_shift_meet sym bv wv)
  obtain ⟨_,_,q,vw⟩ := scale v fv (fun h => h w (sym _ _ wv))
  obtain ⟨u,au⟩ := m.1 a
  have yu := rsl_read sym (rb_shift_back q) vw
    (m.2.1 we fa zy au (rsl_read sym q vw za))
  have uv := ((frame_directional sym).mpr yu v (.inl (fun _ => Iff.rfl))).mp yv
  obtain ⟨_,_,r,uw⟩ := scale u (step_silent m au fa) (fun h => h v uv)
  have ao := cancel au ow (ge_touch (r.1.aligned uw) uv wv)
  exact (sc_origin p wa).mpr (fun t at' => zero t ((ao t).mp at')) e we

theorem step_exclude (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : StepForward Q e f N) (ow : N o w)
    (cancel : ∀ {x y u v}, N x u → N y v → Contact.Row Q u v → Contact.Row Q x y)
    (scale : ∀ x, sx_quiet Q f x → ¬ Origin Q x → ∃ H G, sc_pair Q H G ∧ H x w)
    (fw : sx_quiet Q f w) (fv : sx_quiet Q f v)
    (reach : ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t)
    (we : Q w e) (qe : Q q e) (wv : Q w v) (qv : Q q v)
    (eb : sx_quiet Q e b) (bv : Q b v) : sx_quiet Q f q := by
  intro a fa qa
  apply reach a (frame_direction.mpr (rw_align fa)) (fun z => z q (sym _ _ qa))
  rintro ⟨_,_,p,h⟩
  have fb : sx_quiet Q f b := by
    intro i fi bi
    apply reach i (frame_direction.mpr (rw_align fi)) (fun z => z b (sym _ _ bi))
    rintro ⟨_,_,r',k⟩
    have pair := sc_join (rb_shift_back r') p
    obtain ⟨z,bz⟩ := pair.2.1.1 b
    have za := sym _ _ ((pair.2.2 ⟨f,k,h⟩ bz).mp (sym _ _ bi))
    have fz := rsl_read sym (rb_shift_back p) h (rb_shift_meet sym za qa)
    have ez := oc_quiet sym (sc_swap sym pair) bz eb
    obtain ⟨y,zy,yv⟩ := step_cross sym loop zero both m ow we qe qv ez fz
    exact step_block sym zero m ow cancel scale we fw fv wv zy yv bv (sc_swap sym pair) bz
  exact blank_both sym zero both eb fb v bv

/-- The two marks are perpendicular before any reverse test. -/
theorem step_marks (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (rows : ∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u)
    (ax : ∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) : sx_quiet Q f e := by
  obtain ⟨w,r,we,fw,step,fr,live⟩ := step_live sym loop run zero rows ff share
  obtain ⟨_,m,ow,cancel⟩ := step_travel sym loop run zero rows ax we fw step fr live
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have one := blank_total share
  obtain ⟨v,fv⟩ := one f
  obtain ⟨j,ej⟩ := one e
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  intro t ft et
  apply reach t (frame_direction.mpr (rw_align ft)) (fun z => z e (sym _ _ et))
  rintro ⟨_,_,a,h⟩
  obtain ⟨b,eb,bv⟩ := step_across sym loop run zero rows ff we fw ej fv a h et
  have all : ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Row Q f p := by
    intro p q pf qe pq
    have vq := (fv.2 p q pf qe pq Eq Eq (repeat_paired.mpr (sc_refl Q)) v p rfl rfl).mpr pf
    have fq := step_exclude sym loop zero (step_both rows) m ow cancel
      (fun _ => step_scale sym loop run zero rows we fw) fw fv.1 reach
      we qe (sym _ _ vw) (sym _ _ vq) eb bv
    have qw := step_both rows q w ((frame_directional sym).mpr (rb_shift_meet sym qe we))
      ((frame_directional sym).mpr fun i fi =>
        ⟨fun h => (fq i fi h).elim,fun h => (fw i fi h).elim⟩)
    have pw : sx_quiet Q p w := fun i pi wi => pq i pi ((qw i).mpr wi)
    exact blank_unique one ff pf we fw pw
  exact blank_output sym share (blank_collapse sym zero all fw) zero e we

#print axioms step_cross
#print axioms step_block
#print axioms step_exclude
#print axioms step_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
