import RHRereadPaths


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}






/-- The first row determines a scalar x. Apply the change taking e
    to y to find the reading of the same row at y. -/
theorem reread_value (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (ax : RawRead Q e a e x) (p : Contact.Paired Q H G)
    (ey : H e y) (xz : H x z) : RawRead Q e a y z :=
  raw_of_match sym ee run ((p.1.2.2 xz e).mp ax.1)
    (raw_second ax.2.1 (rb_shift_back (sc_swap sym (repeat_paired.mp p))) ey xz)

theorem reread_rename (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (r : RawRead Q e a y z) (zw : Contact.Row Q z w) : RawRead Q e a y w :=
  raw_of_match sym ee run (frame_direction.mpr (am_along (frame_direction.mp r.1) zw))
    (fun H G p i j ai ej => (r.2.1 H G p i j ai ej).trans (rw_column sym zw))

theorem reread_null (sym : ∀ x y, Q x y → Q y x)
    (zy : Origin Q y) (zz : Origin Q z) : RawRead Q e a y z :=
  ⟨.inr (fun ⟨t,_,zt⟩ => zz t zt),fun _ _ _ i j _ _ =>
    ⟨fun h => (zy i (sym _ _ h)).elim,fun h => (zz j (sym _ _ h)).elim⟩,.inl zz⟩

theorem reread_switch (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (comm : hs_pair_order Q)
    (ax : RawRead Q e a e x) (by' : RawRead Q e b e y)
    (r : RawRead Q e a y z) : RawRead Q e b x z := by
  rcases contact_reach sym ee run (frame_direction.mp by'.1) with zy|⟨H,G,p,ey⟩
  · have zz : Origin Q z := by
      rcases r.2.2 with zero|⟨_,_,i,_,_,iy⟩
      · exact zero
      exact (zy i (sym _ _ iy)).elim
    rcases contact_reach sym ee run (frame_direction.mp ax.1) with zx|⟨_,_,q,ex⟩
    · exact reread_null sym zx zz
    obtain ⟨v,yv⟩ := q.1.1 y
    have zv := (sc_origin q yv).mp zy
    exact reread_rename sym ee run (reread_value sym ee run by' (repeat_paired.mpr q) ex yv)
      (fun t => ⟨fun vt => (zv t vt).elim,fun zt => (zz t zt).elim⟩)
  obtain ⟨v,xv⟩ := p.1.1 x
  have vz := raw_unique sym ee run (reread_value sym ee run ax (repeat_paired.mpr p) ey xv) r
  rcases contact_reach sym ee run (frame_direction.mp ax.1) with zx|⟨_,_,q,ex⟩
  · have zv := (sc_origin p xv).mp zx
    exact reread_null sym zx (fun t zt => zv t ((vz t).mpr zt))
  obtain ⟨u,yu⟩ := q.1.1 y
  have uv := comm p q ey yu ex xv
  exact reread_rename sym ee run (reread_value sym ee run by' (repeat_paired.mpr q) ex yu)
    (fun t => (uv t).trans (vz t))

/-- A comparison of four readings at one unit tests all paired
    actions simultaneously. No transformation is selected. -/
theorem reread_transpose (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ↔ hs_pair_order Q := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  constructor
  · intro cross H G A B x a b c d p q xa ab xc cd
    obtain ⟨u,eu⟩ := p.1.1 e
    obtain ⟨i,ei⟩ := q.1.1 e
    obtain ⟨v,uv⟩ := q.1.1 u
    obtain ⟨j,ij⟩ := p.1.1 i
    obtain ⟨s,_,su,_⟩ := raw_involution sym ee run
      (((repeat_paired.mpr p).1.2.2 eu e).mp (.inl am_refl))
    obtain ⟨t,_,ti,_⟩ := raw_involution sym ee run
      (((repeat_paired.mpr q).1.2.2 ei e).mp (.inl am_refl))
    have read := reread_value sym ee run su (repeat_paired.mpr q) ei uv
    have vj := raw_unique sym ee run ((cross s t u i v su ti).mp read)
      (reread_value sym ee run ti (repeat_paired.mpr p) eu ij)
    exact reread_pin total (repeat_paired.mpr (sc_join p q)) (repeat_paired.mpr (sc_join q p))
      ⟨u,eu,uv⟩ ⟨i,ei,ij⟩ vj ⟨a,xa,ab⟩ ⟨c,xc,cd⟩
  intro comm a b x y z ax by'
  exact ⟨reread_switch sym ee run comm ax by',reread_switch sym ee run comm by' ax⟩

/-- The four readings are equivalent to exact invariance under every
    paired change of the two slots. -/
theorem reread_symmetries (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ((∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ↔ (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a))) ∧
    ((∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ↔ (∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a))) :=
  ⟨(reread_transpose cells).trans (reread_order cells).2,
    (reread_transpose cells).trans (reread_order cells).1.symm⟩

#print axioms reread_value
#print axioms reread_rename
#print axioms reread_null
#print axioms reread_switch
#print axioms reread_transpose
#print axioms reread_symmetries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
