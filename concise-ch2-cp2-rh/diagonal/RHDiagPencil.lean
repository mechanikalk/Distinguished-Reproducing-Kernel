import RHDiagReverse
import RHEarlyAddLaws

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

/-- Each row meeting f is a translate of f by its own e reading. -/
theorem diag_translate (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f)) (pf : Q p f) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e p a ∧ AxisSum Q f o a f p := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have total := (lift_equality.mp eq).1
  have oe := step_unit ee zero sym total ((spin_quiet sym).mpr fe)
  obtain ⟨a,ea,pa⟩ := step_project total p
  obtain ⟨y,M,m,oa,fy⟩ := axis_sum_total sym ee zero (echo_run sym norm ee fe)
    slide oe (frame_direction.mp ea) f
  have fo : Contact.Agree Q e f o := fun t et =>
    ⟨fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  have ya := (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e ee) fy oa).mp ((frame_directional sym).mp fo))
  have fp := (frame_directional sym).mpr (rb_shift_meet sym ff pf)
  have keep := (frame_directional sym).mpr (m.along fy)
  have yp := lift_two_axes eq y p (fun t et => (ya t et).trans (pa t et).symm)
    (fun t ft => (keep t ft).symm.trans (fp t ft))
  exact ⟨a,ea,pa,axis_sum_move sym ⟨M,m,oa,fy⟩ am_refl am_refl yp⟩

/-- A normalized test perpendicular to p always exists. Pull the blank
    back through the translate giving p, then join that predecessor to f. -/
theorem diag_pencil (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f)) (pf : Q p f) :
    ∃ q, Q q e ∧ ∀ t, Contact.A Q p t → ¬ Q q t := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨_,_,_,_,m,_,fp⟩ := diag_translate r zero ee ff fe eq slide pf
  obtain ⟨n,no⟩ := m.toParallel.onto o
  have aux : ∃ q, Q q e ∧ Contact.Agree Q q f n := by
    rcases probe e n with ⟨i,_,ni⟩|miss
    · have en := (spin_axis sym ee (echo_run sym norm ee fe) eq ((spin_quiet sym).mpr fe)).mp
        (show sx_quiet Q f n from fun t ft nt => zero t ((m.along no t ft).mp nt))
      obtain ⟨k,nk,fk⟩ := join n f (echo_off sym norm ee fe en (.inl (fun _ => Iff.rfl)) ni ff)
      obtain ⟨_,_,pair,h⟩ := echo_move sym norm ee en ni
      obtain ⟨q,qk⟩ := pair.2.1.2.1 k
      have qe := sym _ _ ((pair.2.2 h qk).mpr nk)
      exact ⟨q,qe,echo_read sym norm qe (frame_direction.mpr (pair.2.1.aligned qk)) fk nk⟩
    exact ⟨e,ee,fun t et => ⟨fun h =>
      (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim,
      fun h => (miss t et h).elim⟩⟩
  obtain ⟨q,qe,fn'⟩ := aux
  have po := (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e qe) fp no).mp ((frame_directional sym).mp fn'))
  have qp : ∀ t, Contact.A Q q t → ¬ Q p t := fun t qt h => zero t ((po t qt).mp h)
  exact ⟨q,qe,fun t pt h => echo_quiet sym norm pf qp pt (.inl (fun _ => Iff.rfl)) (sym _ _ h)⟩

/-- A scaling taking e to its predecessor exchanges the two.
    Apply the scaled unit step in reverse and compare its input at zero. -/
theorem diag_flip (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (oe : LocalStep Q e f o e) (no : LocalStep Q e f n o)
    (pair : sc_pair Q H G) (en : H e n) (ny : H n y) : Contact.Row Q y e := by
  obtain ⟨b,ob⟩ := pair.1.1 o
  have zb := (sc_origin pair ob).mp zero
  have bo : SameRow Q b o := fun t => ⟨fun h => (zb t h).elim,fun h => (zero t h).elim⟩
  have sum := axis_sum_pair sym zero pair (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) en ny ob
  obtain ⟨z,zy⟩ := slide.toParallel.onto y
  have zb' := single (show AxisSum Q f o n y z from ⟨_,axis_slide_back slide,no,zy⟩) sum
  exact pmx_row sym (pmx_of slide.toParallel) zy oe (am_trans zb' bo)

/-- Apply the predecessor scaling at an arbitrary normalized pair.
    The two orders of applying it and the scale taking e to a agree. -/
theorem diag_negative (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (comm : hs_pair_order Q) (no : LocalStep Q e f n o)
    (pair : sc_pair Q H G) (en : H e n) (fj : H f j)
    (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) :
    Contact.Match Q j q p e := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨a,ea,pa,T,m,oa,fp⟩ := diag_translate r zero ee ff fe eq slide pf
  have aj : Contact.A Q f j := frame_direction.mpr (pair.1.aligned fj)
  rcases echo_cases sym norm ee a with blank|⟨i,ai⟩
  · have row := lift_two_axes eq p f (fun t et => ⟨fun h => (blank t ((pa t et).mp h)).elim,
      fun h => (echo_quiet sym norm ee fe et (.inl (fun _ => Iff.rfl)) (sym _ _ h)).elim⟩)
      ((frame_directional sym).mpr (rb_shift_meet sym pf ff))
    have pj := (echo_line sym norm ff (show Contact.A Q f p from .inl row) pf j).mp aj
    intro A B test l k jl pk
    have pl := (test.1.2.2 jl p).mp pj
    have fk := (test.1.2.2 pk f).mp (.inl row)
    exact ⟨fun h => (pq l pl (sym _ _ h)).elim,fun h => (fe k fk (sym _ _ h)).elim⟩
  have oe := step_unit ee zero sym (lift_equality.mp eq).1 ((spin_quiet sym).mpr fe)
  obtain ⟨_,_,sc,ha⟩ := echo_move sym norm ee ea ai
  obtain ⟨b,nb⟩ := sc.1.1 n
  obtain ⟨w,ow⟩ := sc.1.1 o
  have zw := (sc_origin sc ow).mp zero
  have sum := axis_sum_pair sym zero sc (show AxisSum Q f o e n o from ⟨_,slide,oe,no⟩) ha nb ow
  obtain ⟨z,bz⟩ := m.toParallel.total b
  have row := single (show AxisSum Q f o a b z from ⟨T,m,oa,bz⟩) sum
  have qp : ∀ t, Contact.A Q q t → ¬ Q p t := fun t qt h =>
    echo_quiet sym norm qe pq qt (.inl (fun _ => Iff.rfl)) (sym _ _ h)
  have pz : Contact.Agree Q q p z := fun t qt =>
    ⟨fun h => (qp t qt h).elim,fun h => (zw t ((row t).mp h)).elim⟩
  have fb := (frame_directional sym).mpr ((m.toParallel.compare (fun z => z e qe) fp bz).mpr
    ((frame_directional sym).mp pz))
  obtain ⟨y,ny⟩ := pair.1.1 n
  obtain ⟨u,bu⟩ := pair.1.1 b
  obtain ⟨v,yv⟩ := sc.1.1 y
  have ye := diag_flip sym zero slide single oe no pair en ny
  have va := rw_pair_congr sc yv ha ye
  have uv := comm sc pair nb bu ny yv
  have ju := (diag_pair sym pair fj bu).mpr fb
  have ja : Contact.Agree Q q j a := fun t qt => (ju t qt).trans ((uv t).trans (va t))
  have same : Contact.Match Q j q a q := raw_transpose sym
    (fun _ _ test _ _ qi qk => (hs_read_aligned sym ((frame_directional sym).mp ja)
      ((repeat_paired.mp test).1.aligned qi)).trans
        (sc_row (repeat_paired.mp test) qi qk a))
  have eqe := (frame_directional sym).mpr (rb_shift_meet sym qe ee)
  apply raw_chain same
  intro A B test l k al pk
  have el := (test.1.2.2 al e).mp ea
  have kl := (diag_pair sym (repeat_paired.mp test) pk al).mpr pa
  exact (show Q l q ↔ Q l e from
    ⟨fun h => sym _ _ ((eqe l el).mp (sym _ _ h)),fun h => sym _ _ ((eqe l el).mpr (sym _ _ h))⟩).trans
      (kl e (.inl (fun _ => Iff.rfl))).symm

/-- The perpendicular image of the unit is the f reading of the second
    corner. The diagonal comparison proves that this image contacts itself. -/
theorem diag_first (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (slide : Slide Q f (LocalStep Q e f))
    (single : ∀ {a x u v}, AxisSum Q f o a x u → AxisSum Q f o a x v → SameRow Q u v)
    (comm : hs_pair_order Q) (de : Q d e) (df : Q d f)
    (ce : Q c e) (dc : ∀ t, Contact.A Q d t → ¬ Q c t) :
    ∃ j, Contact.A Q f j ∧ Q j j ∧ LocalStep Q e f j c ∧ PathTurn Q f e e j := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have run := echo_run sym norm ee fe
  have quiet := (spin_quiet sym).mpr fe
  have proj := fun x => echo_self sym norm zero ff (probe f x)
  obtain ⟨j,fj,cj⟩ := proj c
  have jc := diag_unit r zero ee fe de df fj ce cj
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  have oe := step_unit ee zero sym (lift_equality.mp eq).1 quiet
  have live : ¬ Origin Q n := by
    intro blank
    have ne : Contact.Agree Q e n o := fun t _ =>
      ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
    have bad := ((lift_equality.mp eq).2 e n o o e no oe).mp ne
    exact zero e ((bad e (.inl (fun _ => Iff.rfl))).mpr ee)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym ee run (frame_direction.mp en)).resolve_left live
  obtain ⟨i,fi⟩ := pair.1.1 f
  have fo := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  have ni := (diag_pair sym pair fi h).mpr fo
  have nj := ((lift_equality.mp eq).2 d n j o c no jc).mpr
    (fun t dt => ⟨fun h => (zero t h).elim,fun h => (dc t dt h).elim⟩)
  have ij := echo_separate sym norm (sym _ _ df) (frame_direction.mpr (pair.1.aligned fi)) fj
    (fun t dt => (ni t dt).trans (nj t dt))
  have compare := fun p q (pf : Q p f) (qe : Q q e) (pq : ∀ t, Contact.A Q p t → ¬ Q q t) =>
    spin_change ij (diag_negative r zero ee ff fe eq slide single comm no pair h fi pf qe pq)
  have hit := (compare d c df ce dc Eq Eq (repeat_paired.mpr (sc_refl Q)) j d rfl rfl).mpr de
  refine ⟨j,fj,(cj j fj).mp (sym _ _ hit),jc,fun t et h =>
    echo_quiet sym norm ee fe et fj (sym _ _ h),?_⟩
  intro p q pf qe pq
  exact (incidence_match sym ee (normalize_axis sym norm ee)).mp (compare p q pf qe pq)

#print axioms diag_translate
#print axioms diag_pencil
#print axioms diag_flip
#print axioms diag_negative
#print axioms diag_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
