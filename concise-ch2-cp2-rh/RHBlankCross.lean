import RHBlankStep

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


/-- A contact with the f direction at e would place a live point
    silent at e in contact with v, the answer at f. -/
theorem blank_across (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (we : Q w e) (fw : sx_quiet Q f w) (ej : TestAt Q f e e j) (fv : TestAt Q f e f v)
    (p : sc_pair Q H G) (ft : H f t) (et : Q e t) :
    ∃ b, sx_quiet Q e b ∧ Q b v := by
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  obtain ⟨_,_,a,vw'⟩ := blank_scale sym loop run zero eq we fw fv.1 (fun z => z w vw)
  obtain ⟨i,ji⟩ := p.1.1 j
  have iw := (ej.2 f w ff we fw _ _ (repeat_paired.mpr p) i t ji ft).mpr (sym _ _ et)
  obtain ⟨b,bi⟩ := a.2.1.2.1 i
  have eb := oc_quiet sym (rb_shift_back (sc_swap sym a)) bi (oc_quiet sym p ji ej.1)
  exact ⟨b,eb,sym _ _ ((a.2.2 vw' bi).mpr (sym _ _ iw))⟩

/-- If z is silent along e and matches q on f, a change carrying
    the blank to w must carry z to the row of q. Any common
    contact v of q and w is then silent against z. -/
theorem blank_cross (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f N) (ow : N o w)
    (back : ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y)
    (we : Q w e) (qe : Q q e) (wv : Q w v) (qv : Q q v)
    (ez : sx_quiet Q e z) (same : Same Q f z q) : sx_quiet Q v z := by
  obtain ⟨y,zy⟩ := m.1 z
  have zo : Same Q e z o := fun t et =>
    ⟨fun h => (ez t et h).elim,fun h => (zero t h).elim⟩
  have yw := m.2.1 (fun h => h e loop) zy ow zo
  have wq := rb_shift_meet sym we qe
  have yq := both y q
    ((frame_directional sym).mpr (fun t et => (yw t et).trans (wq t et)))
    ((frame_directional sym).mpr (fun t ft => (m.2.2 zy t ft).symm.trans (same t ft)))
  have yv := (yq v).mpr qv
  have test := back v z o y w zy ow ((frame_directional sym).mpr (rb_shift_meet sym yv wv))
  exact (spin_quiet sym).mpr fun t vt zt => zero t ((test t vt).mp zt)

/-- A single contact of q on f would give a paired image of b
    with the same reading there. The previous test forbids this.
    The double negations are eliminated only into False. -/
theorem blank_exclude (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f N) (ow : N o w)
    (back : ∀ k x y u v, N x u → N y v → Contact.Agree Q k u v → Contact.Agree Q k x y)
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
    have vz := blank_cross sym loop zero both m ow back we qe wv qv ez fz
    have vb := oc_quiet sym (rb_shift_back (sc_swap sym pair)) bz vz
    exact (spin_quiet sym).mp vb v (.inl (fun _ => Iff.rfl)) bv
  exact blank_both sym zero both eb fb v bv

#print axioms blank_across
#print axioms blank_cross
#print axioms blank_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
