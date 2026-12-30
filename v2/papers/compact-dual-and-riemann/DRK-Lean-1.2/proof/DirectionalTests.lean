import RowIdentities

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

/-! ## Directions -/
namespace Contact
variable {X : Type} (Q : X → X → Prop)

/-- Two names have the same row. -/
def Row (x y : X) := ∀ t, Q x t ↔ Q y t

/-- (4) The direction determined by k. -/
def A (k x : X) := Row Q x k ∨ ¬ ∃ t, Q k t ∧ Q x t

/-- (5) Agreement in that direction. -/
def Agree (k x y : X) := ∀ t, A Q k t → (Q x t ↔ Q y t)

/-- All directional readings together recover exactly the original row agreement. -/
theorem whole (x y : X) : Row Q x y ↔ ∀ k, Agree Q k x y := by
  constructor
  · exact fun r _ t _ => r t
  · exact fun readings t => readings t t (.inl (fun _ => Iff.rfl))

end Contact

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHBlankDirection -/
section
variable {X : Type} {Q R : X → X → Prop} {o : X}

/-- Point recovery by (4) and (5) is equivalent to interchanging
    a point with the blank in (5). This holds for any binary relation
    with a blank row, even without symmetry. -/
theorem blank_switch (zero : ∀ t, ¬ Q o t) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
    ∀ k, Contact.Agree Q k o k ↔ Contact.Agree Q o k o := by
  have ko (k : X) : Contact.A Q k o := .inr fun ⟨t,_,ot⟩ => zero t ot
  have ok (k : X) : Contact.A Q o k := .inr fun ⟨t,ot,_⟩ => zero t ot
  constructor
  · intro point k
    exact ⟨fun same t _ => ((point k o).mpr ⟨ko k,same⟩ t).symm,
      fun same t _ => (same t (ok t)).symm⟩
  intro swap k x
  refine ⟨fun row => ⟨.inl row,fun t _ => row t⟩,?_⟩
  rintro ⟨row|apart,same⟩
  · exact row
  have test : Contact.Agree Q k o k := fun t kt =>
    ⟨fun h => (zero t h).elim,fun h => (apart ⟨t,h,(same t kt).mpr h⟩).elim⟩
  have blank : ∀ t, ¬ Q k t := fun t h => zero t (((swap k).mp test t (ok t)).mp h)
  exact fun t => same t (.inr fun ⟨u,ku,_⟩ => blank u ku)

/-- Any common-output test is symmetric in its two inputs. It is
    enough that it represents (5) on the two orders involving o.
    No diagonal or totality condition on R is needed. -/
theorem blank_recognize (zero : ∀ t, ¬ Q o t)
    (toBlank : ∀ k, Contact.Agree Q k o k → ∃ u, R o u ∧ R k u)
    (fromBlank : ∀ k, (∃ u, R k u ∧ R o u) → Contact.Agree Q o k o) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  apply (blank_switch zero).mpr
  intro k
  constructor
  · intro same
    obtain ⟨u,ou,ku⟩ := toBlank k same
    exact fromBlank k ⟨u,ku,ou⟩
  exact fun same t _ => (same t (.inr fun ⟨u,ou,_⟩ => zero u ou)).symm

end

/-! ## RHClearing -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b m p t x y : X}
variable {A B : X → X → Prop}

/-- Compare contacts by applying the same motion to a mark and a probe. -/
def Matches (Q : X → X → Prop) (e x y a : X) : Prop :=
  ∀ A B, pmv_pair Q A B → ∀ t b, A e t → A y b → (Q x b ↔ Q a t)

theorem matches_value (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    Matches Q e x y a ↔ ap_value Q e o x y a := by
  constructor
  · intro m
    refine ⟨ra,?_⟩
    rintro t b (⟨to',bo⟩|⟨A,B,p,et,yb⟩)
    · constructor
      · intro xb
        exact (ra_origin w x ((bo x).mp (w.1 x b xb))).elim
      intro at'
      exact (ra_origin w a ((to' a).mp (w.1 a t at'))).elim
    exact m A B p t b et yb
  intro h A B p t b et yb
  exact h.2 (.inr ⟨A,B,p,et,yb⟩)

end

/-! ## RHContactCorner -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f t x y z : X}
variable {h : X}
variable {R : X → X → Prop}

/-- A neutral, compatible total relation reads a corner of two
    consecutive perpendicular directions. Neither an opposite nor
    any algebraic law of the relation is an input. -/
theorem contact_corner {W : X → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (probe : ProbeSum Q W)
    (entry : W e f x) : Same Q e x e ∧ Same Q f x f := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have f0 : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have e0 : Same Q f e o := fun t ft =>
    ⟨fun h => (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim,
      fun h => (zero t h).elim⟩
  exact ⟨probe.compatible ne (fun _ _ => Iff.rfl) f0 entry (probe.zero zero e).2,
    probe.compatible nf e0 (fun _ _ => Iff.rfl) entry (probe.zero zero f).1⟩

end

/-! ## RHFrameDirection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {a b k r t x y z : X}
variable {h : X}
variable {A : X × X}

/-- The direction in (4) includes every name of a point. -/
theorem frame_direction : Contact.A Q k x ↔ Aligned Q k x := by
  constructor
  · rintro (same|apart)
    · exact ⟨k,.inl rfl,fun t => (same t).symm⟩
    exact ⟨x,.inr apart,fun _ => Iff.rfl⟩
  rintro ⟨z,rfl|apart,row⟩
  · exact .inl (fun t => (row t).symm)
  exact .inr (fun ⟨t,kt,xt⟩ => apart ⟨t,kt,(row t).mpr xt⟩)

/-- Symmetry lets a repeated name be substituted in the second slot. -/
theorem frame_directional (sym : ∀ a b, Q a b → Q b a) :
    Contact.Agree Q k x y ↔ Same Q k x y := by
  constructor
  · exact fun h t r => h t (frame_direction.mpr ⟨t,r,fun _ => Iff.rfl⟩)
  intro h t a
  obtain ⟨z,r,row⟩ := frame_direction.mp a
  have eq (b : X) : Q b z ↔ Q b t :=
    ⟨fun bz => sym t b ((row b).mp (sym b z bz)),fun bt => sym z b ((row b).mpr (sym b t bt))⟩
  exact (eq x).symm.trans ((h z r).trans (eq y))

end

/-! ## RHCalibrationAlgebra -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i k l p q r s t u v x y z : X}

/-- The blank names and row equivalence use directions and their
    comparisons alone. -/
def CalBlank (A : X → X → Prop) (x : X) := ∀ t, A x t

def CalRow (E : X → X → X → Prop) (x y : X) := ∀ k, E k x y

/-- Read addition through every total table with a neutral blank and
    compatible comparisons in each nonblank direction. -/
def CalProbe (A : X → X → Prop) (E T : X → X → X → Prop) :=
  (∀ x y, ∃ z, T x y z) ∧
  (∀ {o}, CalBlank A o → ∀ x, T o x x ∧ T x o x) ∧
  ∀ {k x u y v z t}, ¬ CalBlank A k → E k x u → E k y v →
    T x y z → T u v t → E k z t

def CalAdd (A : X → X → Prop) (E : X → X → X → Prop) (x y z : X) :=
  ∃ T, CalProbe A E T ∧ T x y z

/-- A total action fixing the blank and sending the unit to a
    determines the product by a. -/
def CalMul (A : X → X → Prop) (E : X → X → X → Prop) (e o a x y : X) :=
  ∃ N : X → X → Prop, (∀ p, ∃ q, N p q) ∧
    (∀ {k p q r s}, ¬ CalBlank A k → N p r → N q s → E k p q → E k r s) ∧
    N o o ∧ N e a ∧ N x y

theorem calibration_blank (w : rw_marked Q e o f M D P) :
    (∀ t, Contact.A Q x t) ↔ Origin Q x := by
  constructor
  · intro all i xi
    obtain ⟨l,nl,_,quiet⟩ := af_partner w (show ¬ Origin Q x from fun h => h i xi)
    have same : Same Q x l o := fun t rt =>
      ⟨fun lt => (quiet t rt lt).elim,fun ot => (ra_origin w t ot).elim⟩
    have eq := (frame_directional w.1).mpr same
    exact nl (fun t lt => ra_origin w t ((eq t (all t)).mp lt))
  exact fun blank _ => .inr (fun ⟨i,xi,_⟩ => blank i xi)

theorem calibration_row :
    CalRow (Contact.Agree Q) x y ↔ SameRow Q x y := (Contact.whole Q x y).symm

variable {A : X → X → Prop} {E T : X → X → X → Prop}

theorem calibration_probe (blank : ∀ x, CalBlank A x ↔ Origin Q x)
    (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalProbe A E T ↔ ProbeSum Q T := by
  constructor
  · rintro ⟨total,zero,pass⟩
    refine ⟨total,fun {o} h => zero ((blank o).mpr h),?_⟩
    intro k x u y v z t nk xu yv xyz uvt
    exact (read k z t).mp (pass (fun h => nk ((blank k).mp h))
      ((read k x u).mpr xu) ((read k y v).mpr yv) xyz uvt)
  intro g
  refine ⟨g.total,fun {o} h => g.zero ((blank o).mp h),?_⟩
  intro k x u y v z t nk xu yv xyz uvt
  exact (read k z t).mpr (g.compatible (fun h => nk ((blank k).mpr h))
    ((read k x u).mp xu) ((read k y v).mp yv) xyz uvt)

theorem calibration_add_of (blank : ∀ x, CalBlank A x ↔ Origin Q x)
    (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalAdd A E x y z ↔ IntrinsicSum Q x y z :=
  ⟨fun ⟨T,p,h⟩ => ⟨T,(calibration_probe blank read).mp p,h⟩,
   fun ⟨T,p,h⟩ => ⟨T,(calibration_probe blank read).mpr p,h⟩⟩

theorem calibration_mul_of (w : rw_marked Q e o f M D P)
    (blank : ∀ x, CalBlank A x ↔ Origin Q x) (read : ∀ k x y, E k x y ↔ Same Q k x y) :
    CalMul A E e o a x y ↔ am_mul Q e o a x y := by
  apply Iff.trans _ (ad_iff w (an_group w)).symm
  constructor
  · rintro ⟨N,total,pass,oo,ea,xy⟩
    refine ⟨N,total,?_,oo,ea,xy⟩
    intro k p q r s nk pr qs pq
    exact (read k r s).mp (pass (fun h => nk ((blank k).mp h)) pr qs ((read k p q).mpr pq))
  rintro ⟨N,total,pass,oo,ea,xy⟩
  refine ⟨N,total,?_,oo,ea,xy⟩
  intro k p q r s nk pr qs pq
  exact (read k r s).mpr (pass (fun h => nk ((blank k).mpr h)) pr qs ((read k p q).mp pq))

theorem calibration_add (w : rw_marked Q e o f M D P) :
    CalAdd (Contact.A Q) (Contact.Agree Q) x y z ↔ IntrinsicSum Q x y z :=
  calibration_add_of (fun _ => calibration_blank w) (fun _ _ _ => frame_directional w.1)

theorem calibration_mul (w : rw_marked Q e o f M D P) :
    CalMul (Contact.A Q) (Contact.Agree Q) e o a x y ↔ am_mul Q e o a x y :=
  calibration_mul_of w (fun _ => calibration_blank w) (fun _ _ _ => frame_directional w.1)

end

/-! ## RHCalibrationDirection -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k x : X}

/-- Agreement at x detects every distinction visible in any direction. -/
def CalFull (E : X → X → X → Prop) (x : X) :=
  ∀ u v, E x u v → ∀ k, E k u v

/-- Recover the axis using only inclusion between agreement relations. -/
def CalAxis (E : X → X → X → Prop) (k x : X) :=
  CalFull E x ∨ ∀ u v, E k u v → E x u v

theorem calibration_full (w : rw_marked Q e o f M D P) :
    CalFull (Contact.Agree Q) x ↔ Origin Q x := by
  constructor
  · intro full t xt
    have nx : ¬ Origin Q x := fun z => z t xt
    obtain ⟨l,nl,_,quiet⟩ := af_partner w nx
    have zero := ra_origin w
    have agree : Same Q x o l := fun a ra =>
      ⟨fun oa => (zero a oa).elim,fun la => (quiet a ra la).elim⟩
    have row := (Contact.whole Q o l).mpr (full o l ((frame_directional w.1).mpr agree))
    exact nl fun a la => zero a ((row a).mpr la)
  intro zero u v h
  exact (Contact.whole Q u v).mp (fun t => h t (.inr fun ⟨a,xa,_⟩ => zero a xa))

theorem calibration_axis (w : rw_marked Q e o f M D P) :
    CalAxis (Contact.Agree Q) k x ↔ Contact.A Q k x := by
  constructor
  · rintro (full|incl)
    · exact .inr fun ⟨t,_,xt⟩ => (calibration_full w).mp full t xt
    rcases ag_classify w k with blank|⟨a,ka⟩
    · exact .inr fun ⟨t,kt,_⟩ => blank t kt
    have nk : ¬ Origin Q k := fun z => z a ka
    obtain ⟨l,nl,_,kl⟩ := af_partner w nk
    have zero := ra_origin w
    have agree : Same Q k o l := fun t rt =>
      ⟨fun ot => (zero t ot).elim,fun lt => (kl t rt lt).elim⟩
    have xl : Same Q x o l :=
      (frame_directional w.1).mp (incl o l ((frame_directional w.1).mpr agree))
    have quiet : sx_quiet Q x l := fun t rt lt => zero t ((xl t rt).mpr lt)
    exact frame_direction.mpr (af_shorten w nk nl (af_back w nl kl) (af_back w nl quiet))
  intro axis
  rcases ag_classify w x with blank|⟨a,xa⟩
  · exact .inl ((calibration_full w).mpr blank)
  right
  intro u v h
  rcases ag_classify w k with blank|⟨b,kb⟩
  · exact (calibration_full w).mpr blank u v h x
  have nx : ¬ Origin Q x := fun z => z a xa
  have nk : ¬ Origin Q k := fun z => z b kb
  exact (frame_directional w.1).mpr
    ((af_change w nk nx (frame_direction.mp axis) u v).mpr ((frame_directional w.1).mp h))

end

/-! ## RHCalibrationFaces -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d i k l s t x y : X}
variable {K L : X → X → X → Prop}

/-- Reversing the contact polarity leaves every directional comparison
    unchanged. The unit still distinguishes the two contact relations. -/
theorem calibration_faces (s : rax_solution Q e K L) :
    (∀ k x, Contact.A (Links K) k x ↔ Contact.A (Links L) k x) ∧
    (∀ k x y, Contact.Agree (Links K) k x y ↔ Contact.Agree (Links L) k x y) ∧
    ¬ Links K e e ∧ Links L e e := by
  have t := (hs_both_inputs s).1
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨off,onL⟩ := hs_face_order s
  have links : Equivalent (po_flip (Links K) o) (Links L) := by
    rcases au_pair w k l with h|h
    · exact h.2
    exact (off ((h.1 e e).mpr onL)).elim
  have neg := (an_map w).1
  refine ⟨?_,?_,off,onL⟩
  · intro i x
    calc
      Contact.A (Links K) i x ↔ Aligned (Links K) i x := frame_direction
      _ ↔ Aligned (po_flip (Links K) o) i x := (mi_align w.1 neg).symm
      _ ↔ Aligned (Links L) i x := aligned_change links i x
      _ ↔ Contact.A (Links L) i x := frame_direction.symm
  intro i x y
  calc
    Contact.Agree (Links K) i x y ↔ Same (Links K) i x y := frame_directional w.1
    _ ↔ Same (po_flip (Links K) o) i x y := (mi_parallel w.1 neg).symm
    _ ↔ Same (Links L) i x y := links.same i x y
    _ ↔ Contact.Agree (Links L) i x y := (frame_directional (fun _ _ => links_swap)).symm

/-- Reading the input through the compact table gives its original
    directions and agreements, whichever face supplied the contacts. -/
theorem calibration_inputs (s : rax_solution Q e K L) :
    (∀ k x, Contact.A Q k x ↔ Contact.A (Links K) k x) ∧
    (∀ k x y, Contact.Agree Q k x y ↔ Contact.Agree (Links K) k x y) := by
  have read {U : X → X → X → Prop} (d : Equivalent Q (Links U)) :
      (∀ k x, Contact.A Q k x ↔ Contact.A (Links U) k x) ∧
      (∀ k x y, Contact.Agree Q k x y ↔ Contact.Agree (Links U) k x y) := by
    have sym : ∀ a b, Q a b → Q b a :=
      fun a b h => (d b a).mpr (links_swap ((d a b).mp h))
    exact ⟨fun k x => frame_direction.trans ((aligned_change d k x).trans frame_direction.symm),
      fun k x y => (frame_directional sym).trans
        ((d.same k x y).trans (frame_directional (fun _ _ => links_swap)).symm)⟩
  rcases (hs_input_faces s).mp s with d|d
  · exact read d
  obtain ⟨a,b⟩ := read d
  obtain ⟨axis,agree,_⟩ := calibration_faces s
  exact ⟨fun k x => (a k x).trans (axis k x).symm,
    fun k x y => (b k x y).trans (agree k x y).symm⟩

end

/-! ## RHCalibrationMove -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i k p q r s t u v x y z : X}
variable {h : X}
variable {E : X × X}

/-- With a nonblank argument fixed, the other argument may move
    within its reading. A blank argument imposes no restriction. -/
def CalMove (E : X → X → X → Prop) (o k x y : X) :=
  ¬ CalRow E k o → E k x y

theorem calibration_move (w : rw_marked Q e o f M D P) :
    CalMove (Contact.Agree Q) o k x y ↔ (¬ Origin Q k → Same Q k x y) := by
  constructor
  · exact fun h nk => (frame_directional w.1).mp
      (h (fun r => nk ((am_is_zero w).mpr (calibration_row.mp r))))
  exact fun h nk => (frame_directional w.1).mpr
    (h (fun r => nk (calibration_row.mpr ((am_is_zero w).mp r))))

theorem calibration_left (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o x k a) :
    CalMove (Contact.Agree Q) o k x y ↔ ap_value Q e o y k a := by
  constructor
  · intro h
    rcases ag_classify w k with zero|⟨t,kt⟩
    · exact ap_compat w (ap_null w zero y) am_refl am_refl
        (ap_unique w (ap_null w zero x) p)
    have s := (calibration_move w).mp h (fun z => z t kt)
    exact ap_change w p (fun i ri => (s i ri).symm)
  exact fun r => (calibration_move w).mpr (fun nk => ap_equal w nk p r)

theorem calibration_right (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o k x a) :
    CalMove (Contact.Agree Q) o k x y ↔ ap_value Q e o k y a := by
  obtain ⟨b,_,ab,ba,_⟩ := am_star_total w p.1
  have step := calibration_left (y:=y) w (ap_swap w p ab)
  exact ⟨fun h => ap_swap w (step.mp h) ba,fun r => step.mpr (ap_swap w r ab)⟩

/-- Change the first argument by a multiple of a specified vector
    until the prescribed pairing value is reached. -/
theorem calibration_adjust (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (h : ap_value Q e o v y b) (nz : ¬ SameRow Q b o) (x : X) :
    ∃ t u z, am_mul Q e o t v u ∧ IntrinsicSum Q x u z ∧ ap_value Q e o z y a := by
  obtain ⟨c,xc,_⟩ := ap_total w x y
  obtain ⟨d,cd⟩ := (an_group w).reversible.onto c a
  obtain ⟨t,tb⟩ := ap_divide w h.1 (az_diff_axis w xc.1 ra cd) nz
  obtain ⟨u,tv,_⟩ := am_total w (ad_axis w tb) v
  obtain ⟨z,xu⟩ := (an_group w).reversible.toProbeSum.total x u
  exact ⟨t,u,z,tv,xu,ap_add w xc (ap_linear w h tv tb) xu cd⟩

/-- If both basis readings vanish, the second argument is blank. -/
theorem calibration_zero (w : rw_marked Q e o f M D P)
    (p : ap_value Q e o e y a) (q : ap_value Q e o f y b)
    (za : Origin Q a) (zb : Origin Q b) : Origin Q y := by
  have silent (t : X) (p : ap_value Q e o t y o) (live : ¬ Origin Q t) : Same Q t y o := by
    have move := (calibration_right (y:=o) w p).mpr (ap_null w (ra_origin w) t)
    exact (calibration_move w).mp move live
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  exact (am_is_zero w).mpr (av_separate w
    (silent e (ap_compat w p am_refl am_refl ((am_is_zero w).mp za)) ne)
    (silent f (ap_compat w q am_refl am_refl ((am_is_zero w).mp zb)) (af_live w)))

end

/-! ## RHContactCriterion -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a p t x y z : X}
variable {h : X}
variable {R : X → X → Prop}

/-- At any perpendicular representative, the two readings separate
    rows. The axis of the recovered chart need not use this name. -/
theorem contact_joint (w : rw_marked Q e o a M D P) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have af := (rsl_reverse_line w f).mp (fun t et => hs_perp_line rot fe (rw_align et))
  obtain ⟨_,_,p,h⟩ := rsl_orbit w (rsl_nf w) nf af
  intro x y ex fx
  exact av_separate w ((frame_directional w.1).mp ex)
    (rsl_read w.1 (rb_shift_back p) h ((frame_directional w.1).mp fx))

end

/-! ## RHContactReading -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {o j k t u v x y z : X}
variable {h : X}
variable {H G : X → X → Prop}

/-- Read a comparison step at any image of its fixed argument.
    A hit on either side certifies that the fixed row is live. -/
theorem contact_move_image (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (move : CalMove (Contact.Agree Q) o k x y)
    (pair : sc_pair Q H G) (kt : H k t) : Q x t ↔ Q y t := by
  have test (live : ¬ Origin Q t) : Q x t ↔ Q y t := by
    have ne : ¬ CalRow (Contact.Agree Q) k o := by
      intro row
      apply live
      exact (sc_origin pair kt).mp (fun j h => zero j ((calibration_row.mp row j).mp h))
    exact move ne t (frame_direction.mpr ((pair.1.2.2 kt k).mp am_unit))
  exact ⟨fun h => (test (fun z => z x (sym _ _ h))).mp h,
    fun h => (test (fun z => z y (sym _ _ h))).mpr h⟩

/-- To change the other argument, pull the fixed one back through the
    second motion and read the original step at that preimage. -/
theorem contact_move_pair (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (move : CalMove (Contact.Agree Q) o k x y)
    (pair : sc_pair Q H G) (xu : H x u) (yv : H y v) : Q k u ↔ Q k v := by
  obtain ⟨j,jk⟩ := pair.2.1.2.1 k
  have read := contact_move_image sym zero move (rb_shift_back (sc_swap sym pair)) jk
  have test : Q u k ↔ Q v k := (pair.2.2 xu jk).symm.trans (read.trans (pair.2.2 yv jk))
  exact ⟨fun h => sym _ _ (test.mp (sym _ _ h)),fun h => sym _ _ (test.mpr (sym _ _ h))⟩

end

/-! ## RHContactUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e f a t x y : X}
variable {h : X}
variable {R : X → X → Prop}

theorem contact_both (sym : ∀ x y, Q x y → Q y x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (read : Contact.Agree Q e x y) (fx : sx_quiet Q f x) (fy : sx_quiet Q f y) :
    SameRow Q x y :=
  both x y read ((frame_directional sym).mpr (fun t ft =>
    ⟨fun h => (fx t ft h).elim,fun h => (fy t ft h).elim⟩))

theorem contact_equal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (quiet : sx_quiet Q f a) (hit : Q a e) : SameRow Q a e :=
  contact_both sym both ((frame_directional sym).mpr (rb_shift_meet sym hit loop)) quiet
    (fun t ft et => rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))

end

/-! ## RHFrameShift -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {o a b c d i j k p x y z : X}

/-- Transpose the probe itself to swap the two inputs exactly. -/
theorem frame_swap (h : IntrinsicSum Q x y z) : IntrinsicSum Q y x z := by
  obtain ⟨T,p,xyz⟩ := h
  refine ⟨fun a b => T b a,⟨fun a b => p.total b a,?_,?_⟩,xyz⟩
  · intro o zero a
    exact ⟨(p.zero zero a).2,(p.zero zero a).1⟩
  intro k a b c d i j nk ab cd ca db
  exact p.compatible nk cd ab ca db

end

/-! ## RHCalibrationPairing -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c j k p q t u v x y z : X}
variable {h : X}
variable {A E : X × X}

/-- Read a cell by comparing it with (a,e), changing one slot at
    a time. The witnesses are intermediate names, never a supplied
    scalar operation, conjugation, basis complement or pairing. -/
def CalValue (A : X → X → Prop) (E : X → X → X → Prop) (e o x y a : X) :=
  A e a ∧ ∃ q t p,
    CalMove E o e a q ∧ CalMove E o q e t ∧ CalMove E o t q p ∧
    CalMove E o p t y ∧ CalMove E o y p x

theorem calibration_path (w : rw_marked Q e o f M D P)
    (h : ap_value Q e o x y a) :
    ∃ q t p, ap_value Q e o q e a ∧ ap_value Q e o q t a ∧
      ap_value Q e o p t a ∧ ap_value Q e o p y a := by
  have ref := ap_scalar w h.1
  obtain ⟨b,fy,_⟩ := ap_total w f y
  rcases ag_classify w b with zb|⟨k,bk⟩
  · obtain ⟨c,ey,_⟩ := ap_total w e y
    rcases ag_classify w c with zc|⟨j,cj⟩
    · have zero := calibration_zero w ey fy zc zb
      have za := ap_unique w (ap_null w zero x) h
      have ae := ap_compat w (ap_zero w e) am_refl am_refl za
      exact ⟨o,e,o,ae,ae,ae,ap_compat w (ap_zero w y) am_refl am_refl za⟩
    obtain ⟨u,au,_⟩ := am_total w h.1 f
    obtain ⟨q,aq⟩ := (an_group w).reversible.toProbeSum.total a u
    obtain ⟨qe,qf⟩ := ap_coordinates w aq au h.1
    have nz := fun (z : SameRow Q c o) => (am_is_zero w).mpr z j cj
    obtain ⟨t,v,p,tv,uv,py⟩ := calibration_adjust w h.1 ey nz u
    have rv := am_closed w tv am_unit
    exact ⟨q,f,p,qe,qf,(ap_coordinates w (frame_swap uv) au rv).2,py⟩
  have nz := fun (z : SameRow Q b o) => (am_is_zero w).mpr z k bk
  obtain ⟨t,_,p,tv,uv,py⟩ := calibration_adjust w h.1 fy nz a
  exact ⟨a,e,p,ref,ref,(ap_coordinates w uv tv h.1).1,py⟩

theorem calibration_value (w : rw_marked Q e o f M D P) :
    CalValue (Contact.A Q) (Contact.Agree Q) e o x y a ↔ ap_value Q e o x y a := by
  constructor
  · rintro ⟨axis,q,t,p,aq,et,qp,ty,px⟩
    have qe := (calibration_left w (ap_scalar w (frame_direction.mp axis))).mp aq
    have qt := (calibration_right w qe).mp et
    have pt := (calibration_left w qt).mp qp
    have py := (calibration_right w pt).mp ty
    exact (calibration_left w py).mp px
  intro h
  obtain ⟨q,t,p,qe,qt,pt,py⟩ := calibration_path w h
  exact ⟨frame_direction.mpr h.1,q,t,p,(calibration_left w (ap_scalar w h.1)).mpr qe,
    (calibration_right w qe).mpr qt,(calibration_left w qt).mpr pt,
    (calibration_right w pt).mpr py,(calibration_left w py).mpr h⟩

end

/-! ## RHCalibrationTables -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c x y z : X}

/-- Form the cube of the unit translated by a scalar reading. -/
def CalShift (A : X → X → Prop) (E : X → X → X → Prop) (e o a z : X) :=
  ∃ b c, CalAdd A E e a b ∧ CalMul A E e o b b c ∧ CalMul A E e o b c z

/-- Reciprocal on nonzero rows, extended by zero at the pole. -/
def CalRecip (A : X → X → Prop) (E : X → X → X → Prop) (e o a z : X) :=
  (CalRow E a o ∧ CalRow E z o) ∨ CalMul A E e o a z e

/-- The two tables use the same directions, comparisons and marks. -/
def CalCompact (A : X → X → Prop) (E : X → X → X → Prop) (e o x y z : X) :=
  ∃ a, CalValue A E e o x y a ∧ CalShift A E e o a z

def CalPartner (A : X → X → Prop) (E : X → X → X → Prop) (e o x y z : X) :=
  ∃ a b c, CalValue A E e o x y a ∧ CalAdd A E a b o ∧
    CalShift A E e o b c ∧ CalRecip A E e o c z

theorem calibration_shift (w : rw_marked Q e o f M D P) :
    CalShift (Contact.A Q) (Contact.Agree Q) e o a z ↔ ac_shift Q e o a z :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (calibration_add w) (and_congr (calibration_mul w) (calibration_mul w))

theorem calibration_recip (w : rw_marked Q e o f M D P) :
    CalRecip (Contact.A Q) (Contact.Agree Q) e o a z ↔ ac_recip Q e o a z :=
  or_congr (and_congr calibration_row calibration_row) (calibration_mul w)

theorem calibration_compact (w : rw_marked Q e o f M D P) :
    CalCompact (Contact.A Q) (Contact.Agree Q) e o x y z ↔ ac_compact Q e o x y z :=
  exists_congr fun _ => and_congr (calibration_value w) (calibration_shift w)

theorem calibration_partner (w : rw_marked Q e o f M D P) :
    CalPartner (Contact.A Q) (Contact.Agree Q) e o x y z ↔ ac_partner Q e o x y z :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (calibration_value w) (and_congr (calibration_add w)
      (and_congr (calibration_shift w) (calibration_recip w)))

end

/-! ## RHCalibrationTransfer -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i k n p r t u v x y z : X}
variable {h : X}
variable {E F : X → X → X → Prop}

/-- The comparison predicate may be given in a different presentation.
    Substitution is pointwise throughout. -/
theorem calibration_full_of (read : ∀ k x y, E k x y ↔ F k x y) :
    CalFull E x ↔ CalFull F x :=
  ⟨fun p u v h k => (read _ _ _).mp (p u v ((read _ _ _).mpr h) k),
   fun p u v h k => (read _ _ _).mpr (p u v ((read _ _ _).mp h) k)⟩

theorem calibration_axis_of (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    CalAxis E k x ↔ Contact.A Q k x := by
  apply Iff.trans _ (calibration_axis w)
  exact or_congr (calibration_full_of read)
    ⟨fun p u v h => (read _ _ _).mp (p u v ((read _ _ _).mpr h)),
     fun p u v h => (read _ _ _).mpr (p u v ((read _ _ _).mp h))⟩

theorem calibration_move_of (read : ∀ k x y, E k x y ↔ F k x y) :
    CalMove E o k x y ↔ CalMove F o k x y :=
  ⟨fun h n => (read _ _ _).mp (h (fun r => n (fun i => (read _ _ _).mp (r i)))),
   fun h n => (read _ _ _).mpr (h (fun r => n (fun i => (read _ _ _).mpr (r i))))⟩

/-- Reconstruct addition, multiplication and the pairing from the
    same ternary relation. Neither of the two contact tables is an
    argument of the three constructions on the left. -/
theorem calibration_terms (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    (∀ x y z, CalAdd (CalAxis E) E x y z ↔ IntrinsicSum Q x y z) ∧
    (∀ a x y, CalMul (CalAxis E) E e o a x y ↔ am_mul Q e o a x y) ∧
    (∀ x y a, CalValue (CalAxis E) E e o x y a ↔ ap_value Q e o x y a) := by
  have blank (i : X) : CalBlank (CalAxis E) i ↔ Origin Q i :=
    (show (∀ t, CalAxis E i t) ↔ ∀ t, Contact.A Q i t from
      ⟨fun h t => (calibration_axis_of w read).mp (h t),
       fun h t => (calibration_axis_of w read).mpr (h t)⟩).trans (calibration_blank w)
  have same := fun i u v => (read i u v).trans (frame_directional w.1)
  refine ⟨fun _ _ _ => calibration_add_of blank same,
    fun _ _ _ => calibration_mul_of w blank same,?_⟩
  intro x y a
  apply Iff.trans _ (calibration_value w)
  exact and_congr (calibration_axis_of w read) (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr (calibration_move_of read)
      (and_congr (calibration_move_of read) (and_congr (calibration_move_of read)
        (and_congr (calibration_move_of read) (calibration_move_of read)))))

theorem calibration_tables_of (w : rw_marked Q e o f M D P)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) :
    (∀ x y z, CalCompact (CalAxis E) E e o x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, CalPartner (CalAxis E) E e o x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨add,mul,value⟩ := calibration_terms w read
  have plus (x y z : X) := (add x y z).trans (calibration_add w).symm
  have times (x y z : X) := (mul x y z).trans (calibration_mul w).symm
  have pair (x y z : X) := (value x y z).trans (calibration_value w).symm
  have shift (a z : X) :
      CalShift (CalAxis E) E e o a z ↔ CalShift (Contact.A Q) (Contact.Agree Q) e o a z :=
    exists_congr fun _ => exists_congr fun _ =>
      and_congr (plus _ _ _) (and_congr (times _ _ _) (times _ _ _))
  have row (x y : X) : CalRow E x y ↔ CalRow (Contact.Agree Q) x y :=
    ⟨fun p i => (read _ _ _).mp (p i),fun p i => (read _ _ _).mpr (p i)⟩
  constructor
  · intro x y z
    apply Iff.trans _ (calibration_compact w)
    exact exists_congr fun _ => and_congr (pair _ _ _) (shift _ _)
  intro x y z
  apply Iff.trans _ (calibration_partner w)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (pair _ _ _) (and_congr (plus _ _ _)
      (and_congr (shift _ _) (or_congr (and_congr (row _ _) (row _ _)) (times _ _ _))))

end

/-! ## RHCalibrationReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {e o f a i k l p r s x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {E : X → X → X → Prop}

/-- The two response tables are evaluated from a single ternary
    agreement predicate and a unit name. All blank names participate. -/
def CalFirst (E : X → X → X → Prop) (e x y z : X) :=
  ∃ o, CalFull E o ∧ CalCompact (CalAxis E) E e o x y z

def CalSecond (E : X → X → X → Prop) (e x y z : X) :=
  ∃ o, CalFull E o ∧ CalPartner (CalAxis E) E e o x y z

/-- Any recovered blank gives the same answers to both evaluations.
    A unit name may likewise be replaced by any name of its row. -/
theorem calibration_at (s : rax_solution Q e K L)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y)
    (unit : CalRow E e i) (zero : CalFull E a) :
    (∀ x y z, CalCompact (CalAxis E) E i a x y z ↔ K x y z) ∧
    (∀ x y z, CalPartner (CalAxis E) E i a x y z ↔ L x y z) := by
  have ei := calibration_row.mp (show CalRow (Contact.Agree Q) e i from
    fun k => (read k e i).mp (unit k))
  have sol := hs_rebase_solution s ei
  obtain ⟨o,f,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have oa := am_rev ((am_is_zero w).mp
    ((calibration_full w).mp ((calibration_full_of read).mp zero)))
  have p := rw_across (dc_rows w.1) (show SameRow Q i i from am_refl) oa
    (show SameRow Q f f from am_refl) w
  have ref : rax_solution Q i (ac_compact Q i a) (ac_partner Q i a) :=
    rax_solution_iff.mpr (au_build p)
  obtain ⟨k,l⟩ := rax_same_mark ref sol
  obtain ⟨first,second⟩ := calibration_tables_of p read
  exact ⟨fun x y z => (first x y z).trans (k x y z),
    fun x y z => (second x y z).trans (l x y z)⟩

theorem calibration_return (s : rax_solution Q e K L)
    (read : ∀ k x y, E k x y ↔ Contact.Agree Q k x y) (unit : CalRow E e i) :
    (∀ x y z, CalFirst E i x y z ↔ K x y z) ∧
    (∀ x y z, CalSecond E i x y z ↔ L x y z) := by
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := (calibration_full_of read).mpr ((calibration_full w).mpr (ra_origin w))
  obtain ⟨first,second⟩ := calibration_at s read unit zero
  exact ⟨fun x y z => ⟨fun ⟨_,h,r⟩ => ((calibration_at s read unit h).1 x y z).mp r,
      fun k => ⟨o,zero,(first x y z).mpr k⟩⟩,
    fun x y z => ⟨fun ⟨_,h,r⟩ => ((calibration_at s read unit h).2 x y z).mp r,
      fun l => ⟨o,zero,(second x y z).mpr l⟩⟩⟩

end

/-! ## RHLattice -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i n : X}

/-- A square root of minus one. The geometry supplies a witness. -/
def Turn (Q : X → X → Prop) (e o i : X) : Prop :=
  ∃ n, IntrinsicSum Q e n o ∧ am_mul Q e o i i n

theorem turn_exists (w : rw_marked Q e o f M D P) : ∃ i, Turn Q e o i := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,_,_,_,ii,_⟩ := an_quarter w en
  exact ⟨i,n,en,ii⟩

theorem turn_axis (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    Aligned Q e i := by
  obtain ⟨_,_,ii⟩ := hi
  exact ad_axis w ii

end

/-! ## RHLineBasis -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v : X}
variable {g h : X}

/-- One coordinate of a linear combination. -/
def hp_combine (Q : X → X → Prop) (e o l k a b r : X) :=
  ∃ i j, am_mul Q e o l a i ∧ am_mul Q e o k b j ∧ IntrinsicSum Q i j r

/-- Two-coordinate version of the expansion, used on each minor. -/
theorem hp_two (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rs : Aligned Q e s) (rv : Aligned Q e v) (rt : Aligned Q e t)
    (det : hp_minor Q e o a b c d m) (h : hp_minor Q e o u s v t n)
    (ui : hp_combine Q e o a c u v i) (sj : hp_combine Q e o a c s t j)
    (uk : hp_combine Q e o b d u v k) (sl : hp_combine Q e o b d s t l)
    (mn : am_mul Q e o m n r) : hp_minor Q e o i j k l r := by
  obtain ⟨_,_,au,cv,ac⟩ := ui
  obtain ⟨_,_,as',ct,at'⟩ := sj
  obtain ⟨_,_,bu,dv,bd⟩ := uk
  obtain ⟨_,_,bs,dt,bt⟩ := sl
  obtain ⟨p,q,p₁,p₂,sum⟩ := hp_cross_pair w rs rt
    (hp_transpose w (ad_axis w cv) det) (hp_transpose w rv h) au as' cv ct bu bs dv dt mn
  have g := an_group w
  have top := hp_minor_right w (hp_minor_self w ru rs au as' bu bs) p₁ bd bt
    (g.reversible.toProbeSum.zero g.origin p).1
  have bot := hp_minor_right w p₂ (hp_minor_self w rv rt cv ct dv dt) bd bt
    (g.reversible.toProbeSum.zero g.origin q).2
  exact hp_minor_left w top bot ac at' sum

end

/-! ## RHLocalDirections -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q : X → X → Prop}
variable {k t u v x : X}
variable {h : X}
variable {A : X → X → Prop}

/-- Equation (4) is symmetric, even when the input relation is directed. -/
theorem local_incidence (h : Contact.A Q k x) : Contact.A Q x k := by
  rcases h with row|miss
  · exact .inl (fun t => (row t).symm)
  exact .inr (fun ⟨t,xt,kt⟩ => miss ⟨t,kt,xt⟩)

/-- If reading (4) by (5) and reconstructing the directions returns
    exactly (4), the whole-row readings are precisely the universal points. -/
theorem local_full_direction
    (back : ∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) :
    CalFull (Contact.Agree Q) x ↔ ∀ k, Contact.A Q k x := by
  constructor
  · exact fun full k => (back k x).mpr (.inl full)
  intro all u v same
  exact (Contact.whole Q u v).mp (fun t => same t (local_incidence (all t)))

end

/-! ## RHNodes -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d j : X}

theorem denominator_cube (w : rw_marked Q e o f M D P)
    (rd : Aligned Q e d) : ∃ j, hs_cube Q e o d j ∧ Aligned Q e j := by
  obtain ⟨i,di,_⟩ := am_total w rd d
  obtain ⟨j,dj,_⟩ := am_total w rd i
  exact ⟨j,⟨i,di,dj⟩,am_closed w dj (am_closed w di rd)⟩

end

/-! ## RHNorm -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i j m n x y : X}

/-- The norm is a graph on the scalar axis. It uses the recovered adjoint. -/
def NormAt (Q : X → X → Prop) (e o x n : X) : Prop :=
  ∃ y, am_star Q e o x y ∧ am_mul Q e o x y n

theorem norm_zero (w : rw_marked Q e o f M D P) (hx : NormAt Q e o x a) :
    SameRow Q a o ↔ SameRow Q x o := by
  obtain ⟨y,xy,m⟩ := hx
  refine ⟨fun h => ((am_zero w m).mp h).elim id ?_,fun h => (am_zero w m).mpr (.inl h)⟩
  exact fun yo => am_star_congr w (am_star_rev w xy) am_star_zero yo

theorem turn_star (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (ij : am_star Q e o i j) :
    IntrinsicSum Q i j o ∧ am_mul Q e o i j e := by
  obtain ⟨n,en,ii⟩ := hi
  have neg := an_skew w en ii ij
  exact ⟨neg,an_square_inverse w en ii neg⟩

end

/-! ## RHAxisGap -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p n : X}

/-- The diagonal pairing of a scalar is its recovered norm. -/
theorem norm_pair_axis (w : rw_marked Q e o f M D P) (pn : NormAt Q e o p n) :
    ap_value Q e o p p n := by
  obtain ⟨_,star,mul⟩ := pn
  exact hs_pair_product w (am_star_rev w star) mul

end

/-! ## RHPlaneFrame -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j n p q t u v x y z : X}
variable {h : X}
variable {U V : X}

/-- A pair of perpendicular directions of the same nonzero squared length.
    No spanning condition is imposed. -/
def PlaneFrame (Q : X → X → Prop) (e o n u v : X) :=
  ¬ SameRow Q n o ∧ ap_value Q e o u u n ∧ ap_value Q e o v v n ∧ ap_value Q e o u v o

/-- The determinant functional supplies an orthogonal companion at any radius. -/
theorem frame_complete (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x n) (live : ¬ SameRow Q n o) :
    ∃ y, PlaneFrame Q e o n x y ∧ wa Q e f o y x n ∧
      ∀ {u t}, wa Q e f o u x t → ap_value Q e o u y t := by
  obtain ⟨y,dir⟩ := hs_section_direction w x
  obtain ⟨a,yx,h⟩ := hs_section_dual w dir x
  have det := wa_compat w yx am_refl am_refl (ap_unique w h xx)
  exact ⟨y,⟨live,xx,dir det,dir (wa_self w x)⟩,det,dir⟩

/-- Lift only the proof of separation to three homogeneous coordinates. -/
theorem frame_separates (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v)
    (xu : ap_value Q e o x u a) (yu : ap_value Q e o y u a)
    (xv : ap_value Q e o x v b) (yv : ap_value Q e o y v b) : SameRow Q x y := by
  obtain ⟨live,uu,vv,uv⟩ := basis
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have lift {i j c : X} (h : ap_value Q e o i j c) :
      hs_form Q e o true (o,i) (o,j) c :=
    ⟨o,o,c,c,am_star_zero,am_zero_left,h,am_refl,(zero c).1⟩
  have first (i : X) : hs_form Q e o true (e,o) (o,i) o :=
    ⟨o,o,o,o,am_star_zero,am_one_left,ap_zero w i,am_refl,(zero o).1⟩
  have base : hs_frame Q e o true (e,o) (o,u) (o,v) :=
    ⟨(hs_basis_frame w true).1,fun h => live (hs_unique w (lift uu) h),
      fun h => live (hs_unique w (lift vv) h),first u,first v,lift uv⟩
  exact (hs_frame_compare w base (U:=(o,x)) (V:=(o,y))
    (hs_swap w (first x) am_star_zero) (hs_swap w (first y) am_star_zero)
    (lift xu) (lift yu) (lift xv) (lift yv)).2

def FrameSum (Q : X → X → Prop) (e o u v a b x : X) :=
  ∃ p q, am_mul Q e o a u p ∧ am_mul Q e o b v q ∧ IntrinsicSum Q p q x

theorem frame_sum_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (u v : X) :
    ∃ x, FrameSum Q e o u v a b x := by
  obtain ⟨p,au,_⟩ := am_total w ra u
  obtain ⟨q,bv,_⟩ := am_total w rb v
  obtain ⟨x,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  exact ⟨x,p,q,au,bv,pq⟩

theorem frame_sum_read (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v)
    (z : FrameSum Q e o u v a b x) (ai : am_mul Q e o a n i) (bj : am_mul Q e o b n j) :
    ap_value Q e o x u i ∧ ap_value Q e o x v j := by
  obtain ⟨_,uu,vv,uv⟩ := basis
  obtain ⟨p,q,au,bv,pq⟩ := z
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨ap_add w (ap_linear w uu au ai)
      (ap_linear w (ap_swap w uv am_star_zero) bv (am_zero_right w (ad_axis w bv))) pq (zero i).2,
    ap_add w (ap_linear w uv au (am_zero_right w (ad_axis w au)))
      (ap_linear w vv bv bj) pq (zero j).1⟩

theorem frame_expansion (w : rw_marked Q e o f M D P) (basis : PlaneFrame Q e o n u v) (x : X) :
    ∃ a b, FrameSum Q e o u v a b x := by
  obtain ⟨i,xu,_⟩ := ap_total w x u
  obtain ⟨j,xv,_⟩ := ap_total w x v
  obtain ⟨a,ai⟩ := ap_divide w basis.2.1.1 xu.1 basis.1
  obtain ⟨b,bj⟩ := ap_divide w basis.2.1.1 xv.1 basis.1
  obtain ⟨y,h⟩ := frame_sum_total w (ad_axis w ai) (ad_axis w bj) u v
  obtain ⟨yu,yv⟩ := frame_sum_read w basis h ai bj
  obtain ⟨p,q,au,bv,pq⟩ := h
  exact ⟨a,b,p,q,au,bv,(ag_rows w am_refl am_refl (frame_separates w basis yu xu yv xv)).mp pq⟩

end

/-! ## RHChartProbe -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l p q r s t u v x y z : X}
variable {h : X}
variable {sign : Bool}

/-- Evaluation against a second point with the sign of the chosen face. -/
def SignedProbe (Q : X → X → Prop) (e o : X) (sign : Bool) (y x a : X) :=
  ∃ i, ap_value Q e o x y i ∧ hs_sign Q o sign i a

theorem signed_total (w : rw_marked Q e o f M D P) (sign : Bool) (y x : X) :
    ∃ a, SignedProbe Q e o sign y x a := by
  obtain ⟨i,r,_⟩ := ap_total w x y
  obtain ⟨a,s⟩ := hs_sign_total w sign i
  exact ⟨a,i,r,s⟩

theorem signed_axis (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) : Aligned Q e a := by
  obtain ⟨_,r,s⟩ := h
  exact hs_sign_axis w r.1 s

theorem signed_unique (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (k : SignedProbe Q e o sign y x b) : SameRow Q a b := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,r',s'⟩ := k
  exact hs_sign_unique w s s' (ap_unique w r r')

theorem signed_scale (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (ux : am_mul Q e o u x z)
    (ua : am_mul Q e o u a c) : SignedProbe Q e o sign y z c := by
  obtain ⟨i,r,s⟩ := h
  obtain ⟨j,ui,_⟩ := am_total w (ad_axis w ux) i
  exact ⟨j,ap_linear w r ux ui,hs_sign_scale w s ui ua⟩

theorem signed_sum (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign y x a) (k : SignedProbe Q e o sign y z b)
    (xz : IntrinsicSum Q x z u) (ab : IntrinsicSum Q a b c) : SignedProbe Q e o sign y u c := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,r',s'⟩ := k
  obtain ⟨i,jm,ic⟩ := hp_sign_sum w (hs_reverse_sign w s) (hs_reverse_sign w s') ab
  exact ⟨i,ap_add w r r' xz jm,ic⟩

theorem signed_base (w : rw_marked Q e o f M D P)
    (dxy : hs_pair Q e o sign e x e y d) (p : SignedProbe Q e o sign y x a) :
    IntrinsicSum Q e a d := by
  obtain ⟨i,b,xi,ib,eb⟩ := (hs_affine w).mp dxy
  exact (ag_rows w am_refl (signed_unique w (show SignedProbe Q e o sign y x b from ⟨i,xi,ib⟩) p)
    am_refl).mp eb

/-- I + x φ, where φ is the signed evaluation against y. -/
def Tilt (Q : X → X → Prop) (e o : X) (sign : Bool) (x y u v : X) :=
  ∃ a b, SignedProbe Q e o sign y u a ∧ am_mul Q e o a x b ∧ IntrinsicSum Q u b v

theorem tilt_total (w : rw_marked Q e o f M D P) (sign : Bool) (x y u : X) :
    ∃ v, Tilt Q e o sign x y u v := by
  obtain ⟨a,pa⟩ := signed_total w sign y u
  obtain ⟨b,ax,_⟩ := am_total w (signed_axis w pa) x
  obtain ⟨v,ub⟩ := (an_group w).reversible.toProbeSum.total u b
  exact ⟨v,a,b,pa,ax,ub⟩

theorem tilt_unique (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (k : Tilt Q e o sign x y u z) : SameRow Q v z := by
  obtain ⟨_,_,p,b,c⟩ := h
  obtain ⟨_,_,p',b',c'⟩ := k
  exact (an_group w).single ((ag_rows w am_refl (am_congr w b b' (signed_unique w p p') am_refl)
    am_refl).mp c) c'

theorem tilt_scale (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (au : am_mul Q e o a u p) (av : am_mul Q e o a v q) :
    Tilt Q e o sign x y p q := by
  obtain ⟨b,c,pb,bx,uc⟩ := h
  obtain ⟨i,ab,_⟩ := am_total w (ad_axis w au) b
  obtain ⟨j,ac,_⟩ := am_total w (ad_axis w au) c
  exact ⟨i,j,signed_scale w pb au ab,am_compose w ab bx ac,ag_distrib w uc au ac av⟩

theorem tilt_sum (w : rw_marked Q e o f M D P)
    (h : Tilt Q e o sign x y u v) (k : Tilt Q e o sign x y p q)
    (up : IntrinsicSum Q u p a) (vq : IntrinsicSum Q v q b) :
    Tilt Q e o sign x y a b := by
  obtain ⟨c,i,pc,cx,ui⟩ := h
  obtain ⟨d,j,pd,dx,pj⟩ := k
  obtain ⟨r,rr,cd,_⟩ := ah_sum w (ad_axis w cx) (ad_axis w dx)
  obtain ⟨s,rx,_⟩ := am_total w rr x
  exact ⟨r,s,signed_sum w pc pd up cd,rx,raq_medial w ui pj up
    (ad_right w (an_group w) cd cx dx rx) vq⟩

theorem tilt_linear (w : rw_marked Q e o f M D P)
    (s : FrameSum Q e o e f a b p)
    (eu : Tilt Q e o sign x y e u) (fv : Tilt Q e o sign x y f v)
    (pq : Tilt Q e o sign x y p q) : FrameSum Q e o u v a b q := by
  obtain ⟨i,j,ai,bj,ij⟩ := s
  obtain ⟨k,ak,_⟩ := am_total w (ad_axis w ai) u
  obtain ⟨l,bl,_⟩ := am_total w (ad_axis w bj) v
  obtain ⟨z,kl⟩ := (an_group w).reversible.toProbeSum.total k l
  have t := tilt_sum w (tilt_scale w eu ai ak) (tilt_scale w fv bj bl) ij kl
  exact ⟨k,l,ak,bl,(ag_rows w am_refl am_refl (tilt_unique w t pq)).mp kl⟩

end

/-! ## RHFrameAction -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R : X → X → Prop} {F : X}

/-- Changing perpendicular frames preserves the pairing of any two
    linear combinations, including when either combination vanishes. -/
theorem frame_pair (w : rw_marked Q e o f M D P)
    (s : PlaneFrame Q e o n u v) (t : PlaneFrame Q e o n i j)
    (sx : FrameSum Q e o u v a b x) (ty : FrameSum Q e o i j a b y)
    (sp : FrameSum Q e o u v c d p) (tq : FrameSum Q e o i j c d q)
    (xp : ap_value Q e o x p r) : ap_value Q e o y q r := by
  obtain ⟨_,_,au,bv,pq⟩ := sx
  obtain ⟨m,an',_⟩ := am_total w (ad_axis w au) n
  obtain ⟨k,bn,_⟩ := am_total w (ad_axis w bv) n
  obtain ⟨xu,xv⟩ := frame_sum_read w s ⟨_,_,au,bv,pq⟩ an' bn
  obtain ⟨yi,yj⟩ := frame_sum_read w t ty an' bn
  obtain ⟨_,_,cu,dv,ss⟩ := sp
  obtain ⟨_,_,ci,dj,tt⟩ := tq
  obtain ⟨l,_,cl,_⟩ := am_star_total w (ad_axis w cu)
  obtain ⟨h,_,dh,_⟩ := am_star_total w (ad_axis w dv)
  obtain ⟨z,ml,_⟩ := am_total w xu.1 l
  obtain ⟨g,kh,_⟩ := am_total w xv.1 h
  obtain ⟨_,zg⟩ := (an_group w).reversible.toProbeSum.total z g
  have old := ah_add_right w (ah_right w xu cl cu ml) (ah_right w xv dh dv kh) ss zg
  have new := ah_add_right w (ah_right w yi cl ci ml) (ah_right w yj dh dj kh) tt zg
  exact ap_compat w new am_refl am_refl (ap_unique w old xp)

/-- Every pair of frames of equal squared length determines an action.
    Onto and the partner law follow from preservation of all pairings. -/
theorem frame_action (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : PlaneFrame Q e o n u v) (t : PlaneFrame Q e o n i j) :
    ∃ R, TableAction K R ∧ TableAction L R ∧ R u i ∧ R v j := by
  let F := fun x y => ∃ a b, FrameSum Q e o u v a b x ∧ FrameSum Q e o i j a b y
  have total (x : X) : ∃ y, F x y := by
    obtain ⟨a,b,h⟩ := frame_expansion w s x
    obtain ⟨_,_,au,bv,pq⟩ := h
    obtain ⟨y,h'⟩ := frame_sum_total w (ad_axis w au) (ad_axis w bv) i j
    exact ⟨y,a,b,⟨_,_,au,bv,pq⟩,h'⟩
  have names {x y z : X} (xy : F x y) (yz : SameRow Q y z) : F x z := by
    obtain ⟨a,b,old,p,q,ai,bj,pq⟩ := xy
    exact ⟨a,b,old,p,q,ai,bj,(ag_rows w am_refl am_refl yz).mp pq⟩
  have keep : ∀ {x p y q r}, F x y → F p q → ap_value Q e o x p r → ap_value Q e o y q r := by
    rintro x p y q r ⟨_,_,sx,ty⟩ ⟨_,_,sp,tq⟩
    exact frame_pair w s t sx ty sp tq
  have act := hs_pair_to_action w k' l' total names keep
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨F,act,(hs_same_group sol F).2.mp act,
    ⟨e,o,⟨u,o,am_one_left,am_zero_left,(zero u).2⟩,i,o,am_one_left,am_zero_left,(zero i).2⟩,
    ⟨o,e,⟨o,v,am_zero_left,am_one_left,(zero v).1⟩,o,j,am_zero_left,am_one_left,(zero j).1⟩⟩

end

/-! ## RHFrameOrbit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b n s t x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R : X → X → Prop}

/-- An equal diagonal in either table already determines the full orbit.
    The second branch includes the totalized pole of the partner table. -/
theorem shell_orbit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x n) :
    ((∃ z, K x x z ∧ K y y z) ∨ (∃ z, L x x z ∧ L y y z) ↔ ap_value Q e o y y n) ∧
    (ap_value Q e o y y n ↔ ∃ R, TableAction K R ∧ TableAction L R ∧ R x y) ∧
    ((∃ R, TableAction K R ∧ TableAction L R ∧ R x y) →
      (∀ a, K x x a ↔ K y y a) ∧ (∀ b, L x x b ↔ L y y b)) := by
  have move (yy : ap_value Q e o y y n) :
      ∃ R, TableAction K R ∧ TableAction L R ∧ R x y := by
    rcases ro_cases w n with z|live
    · have xy := am_trans ((ah_anisotropic w xx).mp z) (am_rev ((ah_anisotropic w yy).mp z))
      have act := (hs_phase_central w k' l' am_star_one am_one_left
        (R:=am_mul Q e o e) (fun _ _ => Iff.rfl)).1
      have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
      exact ⟨_,act,(hs_same_group sol _).2.mp act,am_move w am_one_left am_refl am_refl xy⟩
    obtain ⟨_,s,_⟩ := frame_complete w xx live
    obtain ⟨_,t,_⟩ := frame_complete w yy live
    obtain ⟨R,h,g,xy,_⟩ := frame_action w k' l' s t
    exact ⟨R,h,g,xy⟩
  refine ⟨⟨?_,?_⟩,⟨move,?_⟩,?_⟩
  · rintro (h|h)
    · exact hs_single_diagonal w (.inl k') h xx
    exact hs_single_diagonal w (.inr l') h xx
  · intro yy
    obtain ⟨R,h,_,xy⟩ := move yy
    obtain ⟨z,kx,_⟩ := (ac_total w x x).1
    have val := (k' x x z).mpr kx
    exact .inl ⟨z,val,(h.compares xy xy z).mp val⟩
  · rintro ⟨R,h,_,xy⟩
    exact (hs_action_linear w k' l' h).1 xy xy xx
  rintro ⟨R,h,g,xy⟩
  exact ⟨h.compares xy xy,g.compares xy xy⟩

end

/-! ## RHActUnit -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {w e o a i k l n p s u v x y : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- All normalized placements can be read before choosing a unit.
    The two alternatives allow either presentation of the contact table. -/
theorem act_unit (s : rax_solution Q e K L) (zero : Origin Q o) :
    (∃ U V, rax_solution Q i U V) ↔ Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i := by
  obtain ⟨p,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have op := (am_is_zero w).mp zero
  apply Iff.trans (un_support.symm.trans ((un_mark_norm w).trans (un_level w)))
  exact or_congr Iff.rfl (exists_congr fun _ =>
    and_congr (ag_rows w am_refl am_refl (am_rev op)) Iff.rfl)

/-- On the contact presentation with a loop at the mark,
    the admissible marks are exactly the diagonal contacts. -/
theorem act_loop (s : rax_solution Q e K L) (loop : Q e e) :
    (∃ U V, rax_solution Q i U V) ↔ Q i i := by
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact un_support.symm.trans ((un_mark_norm w).trans
    ⟨fun h => (ap_contact h).mpr loop,fun hit => (un_level w).mpr (.inl hit)⟩)

/-- A single motion can move to any other unit and preserve both
    input comparisons with their original values held fixed. -/
theorem act_orbit (s : rax_solution Q e K L) :
    (∃ U V, rax_solution Q i U V) ↔ ∃ R, Bridge Q Q R ∧ TableAction K R ∧ TableAction L R ∧ R e i := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · intro atI
    have ii := (un_mark_norm w).mp (un_support.mpr atI)
    obtain ⟨R,g,h,ei⟩ := (shell_orbit w k l (ap_scalar w am_unit) (y:=i)).2.1.mp ii
    refine ⟨R,⟨g.total,g.onto,?_⟩,g,h,ei⟩
    intro x y u v xu yv
    obtain ⟨_,a,_⟩ := ap_total w x y
    exact (ap_contact a).trans (ap_contact ((hs_action_linear w k l g).1 xu yv a)).symm
  rintro ⟨_,_,g,_,ei⟩
  exact un_support.mp ((un_mark_norm w).mpr
    ((hs_action_linear w k l g).1 ei ei (ap_scalar w am_unit)))

end

/-! ## RHActTransport -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {w e o f a b c d i j k l m p q s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X}
variable {R : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Transport the coefficient label alone while keeping both
    arguments literally unchanged. -/
theorem act_labels (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (d : Bridge Q Q R) (ei : R e i) (g : TableAction K R) :
    ∀ x y a c, R a c → (K x y a ↔ U x y c) ∧ (L x y a ↔ V x y c) := by
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,ob⟩ := d.left o
  obtain ⟨j,fj⟩ := d.left f
  have base : rax_solution Q i (ac_compact Q i b) (ac_partner Q i b) :=
    rax_solution_iff.mpr (au_build (rw_across d ei ob fj w))
  obtain ⟨u,v⟩ := rax_same_mark base t
  have h := (hs_same_group s R).2.mp g
  intro x y a c ac
  obtain ⟨p,px⟩ := d.right x
  obtain ⟨q,qy⟩ := d.right y
  exact ⟨(g.compares px qy a).symm.trans ((k p q a).trans
    ((un_compact d ei ob px qy ac).trans (u x y c))),
    (h.compares px qy a).symm.trans ((l p q a).trans
    ((un_partner d ei ob px qy ac).trans (v x y c)))⟩

/-- The same transport preserves scalar application at every
    argument. Neither the vector p nor the answer z moves. -/
theorem act_multiplier (s : rax_solution Q e K L) (d : Bridge Q Q R) (ei : R e i) (g : TableAction K R)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∀ a c p z, R a c → (am_mul Q e o a p z ↔ am_mul Q i b c p z) := by
  obtain ⟨u,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨v,uv⟩ := d.left u
  have ou := (am_is_zero w).mp zero
  have vu := (am_is_zero w).mp ((d.origin uv).mp (ra_origin w))
  have vb := am_trans vu (am_rev ((am_is_zero w).mp blank))
  intro a c p z ac
  obtain ⟨x,xp⟩ := d.right p
  obtain ⟨y,yz⟩ := d.right z
  have same : am_mul Q e u a p z ↔ am_mul Q e u a x y :=
    ⟨(hs_action_linear w k l (hs_action_reverse g)).2.2.2
        (show Reverse R p x from xp) (show Reverse R z y from yz),
      (hs_action_linear w k l g).2.2.2 xp yz⟩
  have moved := same.trans (un_mul d ei uv ac xp yz)
  exact ⟨fun m => hs_rebase_mul w am_refl vb am_refl
      (moved.mp (hs_rebase_mul w am_refl ou am_refl m)),
    fun m => hs_rebase_mul w am_refl (am_rev ou) am_refl
      (moved.mpr (hs_rebase_mul w am_refl (am_rev vb) am_refl m))⟩

/-- For any two solutions there is a common transformation of
    the scalar labels of both faces. Each transformed scalar
    has exactly the same action on the original points. -/
theorem act_transport (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∃ R, Bridge Q Q R ∧ TableAction K R ∧ TableAction L R ∧ R e i ∧
      (∀ x y a c, R a c → (K x y a ↔ U x y c) ∧ (L x y a ↔ V x y c)) ∧
      ∀ a c p z, R a c → (am_mul Q e o a p z ↔ am_mul Q i b c p z) := by
  obtain ⟨R,d,g,h,ei⟩ := (act_orbit s).mp ⟨U,V,t⟩
  exact ⟨R,d,g,h,ei,act_labels s t d ei g,act_multiplier s d ei g zero blank⟩

end

/-! ## RHActCell -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b c d i m n p s t x y z : X}
variable {K L : X → X → X → Prop} {h : X}
variable {R : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- The response of one evaluated cell to a point. Each witness
    supplies a blank, a unit detected by contact, and a coefficient.
    All three witnesses are bound. -/
def CellAction (Q : X → X → Prop) (F : X → X → X → X → Prop) (x y p z : X) :=
  ∃ o i a, Origin Q o ∧ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
    F i x y a ∧ am_mul Q i o a p z

/-- The two actions agree on the original arguments and responses
    without a change of labels in any of the four slots. -/
theorem act_independent (s : rax_solution Q e K L) (t : rax_solution Q i U V)
    (zero : Origin Q o) (blank : Origin Q b) :
    ∀ x y p z,
      ((∃ a, K x y a ∧ am_mul Q e o a p z) ↔ ∃ c, U x y c ∧ am_mul Q i b c p z) ∧
      ((∃ a, L x y a ∧ am_mul Q e o a p z) ↔ ∃ c, V x y c ∧ am_mul Q i b c p z) := by
  obtain ⟨R,d,_,_,_,cells,mul⟩ := act_transport s t zero blank
  intro x y p z
  constructor
  · constructor
    · rintro ⟨a,h,m⟩
      obtain ⟨c,ac⟩ := d.left a
      exact ⟨c,((cells x y a c ac).1).mp h,(mul a c p z ac).mp m⟩
    rintro ⟨c,h,m⟩
    obtain ⟨a,ac⟩ := d.right c
    exact ⟨a,((cells x y a c ac).1).mpr h,(mul a c p z ac).mpr m⟩
  constructor
  · rintro ⟨a,h,m⟩
    obtain ⟨c,ac⟩ := d.left a
    exact ⟨c,((cells x y a c ac).2).mp h,(mul a c p z ac).mp m⟩
  rintro ⟨c,h,m⟩
  obtain ⟨a,ac⟩ := d.right c
  exact ⟨a,((cells x y a c ac).2).mpr h,(mul a c p z ac).mpr m⟩

/-- One solution suffices to evaluate the action obtained by
    ranging over all candidate units and all blank names. -/
theorem act_cell (s : rax_solution Q e K L) (zero : Origin Q o) :
    ∀ x y p z,
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ ∃ a, K x y a ∧ am_mul Q e o a p z) ∧
    (CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ ∃ a, L x y a ∧ am_mul Q e o a p z) := by
  have here := (act_unit (i:=e) s zero).mp ⟨K,L,s⟩
  obtain ⟨first,second⟩ := calibration_return s (E:=Contact.Agree Q) (i:=e)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  intro x y p z
  constructor
  · constructor
    · rintro ⟨b,i,c,blank,hit,h,m⟩
      obtain ⟨U,V,t⟩ := (act_unit s blank).mpr hit
      have read := calibration_return t (E:=Contact.Agree Q) (i:=i)
        (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
      exact (act_independent s t zero blank x y p z).1.mpr ⟨c,(read.1 x y c).mp h,m⟩
    rintro ⟨a,h,m⟩
    exact ⟨o,e,a,zero,here,(first x y a).mpr h,m⟩
  constructor
  · rintro ⟨b,i,c,blank,hit,h,m⟩
    obtain ⟨U,V,t⟩ := (act_unit s blank).mpr hit
    have read := calibration_return t (E:=Contact.Agree Q) (i:=i)
      (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    exact (act_independent s t zero blank x y p z).2.mpr ⟨c,(read.2 x y c).mp h,m⟩
  rintro ⟨a,h,m⟩
  exact ⟨o,e,a,zero,here,(second x y a).mpr h,m⟩

end

/-! ## RHPlaneJacobian -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C : X}
variable {R : X → X → Prop}

theorem area_right (w : rw_marked Q e o f M D P)
    (xy : wa Q e f o x y a) (xz : wa Q e f o x z b)
    (yz : IntrinsicSum Q y z u) (ab : IntrinsicSum Q a b c) : wa Q e f o x u c := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,bj,_⟩ := (an_group w).inverse b
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact wa_flip w (wa_add w (wa_flip w xy ai) (wa_flip w xz bj) yz ij)
    (an_swap w (raq_medial w ai bj ab ij zero))

theorem area_scale_right (w : rw_marked Q e o f M D P)
    (xy : wa Q e f o x y a) (by' : am_mul Q e o b y u)
    (ba : am_mul Q e o b a c) : wa Q e f o x u c := by
  obtain ⟨i,ai,_⟩ := (an_group w).inverse a
  obtain ⟨j,bi,_⟩ := am_total w (ad_axis w by') i
  exact wa_flip w (wa_scale w (wa_flip w xy ai) by' bi)
    (an_swap w (ag_distrib w ai ba bi (am_zero_right w (ad_axis w by'))))

/-- The two columns may be singular. The output is their signed area. -/
theorem area_change (w : rw_marked Q e o f M D P)
    (uv : wa Q e f o u v m) (left : FrameSum Q e o u v a b x)
    (right : FrameSum Q e o u v c d y)
    (minor : hp_minor Q e o a b c d n) (nm : am_mul Q e o n m r) :
    wa Q e f o x y r := by
  obtain ⟨i,j,au,bv,ij⟩ := left
  obtain ⟨k,l,cu,dv,kl⟩ := right
  obtain ⟨p,q,ad,bc,qn⟩ := minor
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨t,pm,_⟩ := am_total w (am_closed w ad (ad_axis w dv)) m
  obtain ⟨s,qm,_⟩ := am_total w (am_closed w bc (ad_axis w cu)) m
  obtain ⟨A,am',_⟩ := am_total w (ad_axis w au) m
  obtain ⟨C,cm,_⟩ := am_total w (ad_axis w cu) m
  obtain ⟨_,da,_⟩ := am_total w (ad_axis w dv) A
  have il := area_scale_right w (wa_scale w uv au am') dv
    (am_move w da am_refl am_refl (am_rev (am_assoc w (aq_comm w ad (ad_axis w dv)) am' pm da)))
  obtain ⟨_,bC,_⟩ := am_total w (ad_axis w bv) C
  have kj := area_scale_right w (wa_scale w uv cu cm) bv
    (am_move w bC am_refl am_refl (am_rev (am_assoc w bc cm qm bC)))
  have ik := area_scale_right w (wa_scale w (wa_self w u) au (am_zero_right w (ad_axis w au)))
    cu (am_zero_right w (ad_axis w cu))
  have jl := area_scale_right w (wa_scale w (wa_self w v) bv (am_zero_right w (ad_axis w bv)))
    dv (am_zero_right w (ad_axis w dv))
  obtain ⟨B,sB,_⟩ := (an_group w).inverse s
  have sr := ad_right w (an_group w) qn qm nm pm
  have tr := ro_back w (an_swap w sr) sB
  exact wa_add w (area_right w ik il kl (zero t).1)
    (area_right w (wa_flip w kj sB) jl kl (zero B).2) ij tr

def PlaneDet (Q : X → X → Prop) (e o f : X) (R : X → X → Prop) (s : X) :=
  ∃ x y, R e x ∧ R f y ∧ wa Q e f o x y s

/-- A graph that takes any two linear combinations to the corresponding
    combinations of the images of the basis scales all areas by its determinant. -/
theorem area_all (w : rw_marked Q e o f M D P)
    (det : PlaneDet Q e o f R d)
    (linear : ∀ a b x y u v, FrameSum Q e o e f a b x →
      R e u → R f v → R x y → FrameSum Q e o u v a b y)
    (xy : wa Q e f o x y n) (xp : R x p) (yq : R y q) (dn : am_mul Q e o d n r) :
    wa Q e f o p q r := by
  obtain ⟨u,v,eu,fv,uv⟩ := det
  obtain ⟨a,b,i,ra,rb,bi,ai⟩ := av_coordinates w x
  obtain ⟨c,k,j,rc,rk,kj,cj⟩ := av_coordinates w y
  have ax : FrameSum Q e o e f a b x := ⟨a,i,am_one_right w ra,bi,ai⟩
  have cy : FrameSum Q e o e f c k y := ⟨c,j,am_one_right w rc,kj,cj⟩
  obtain ⟨m,minor⟩ := hp_minor_total w ra rb c k
  have rm := hp_minor_axis w rc rk minor
  have mn := wa_unique w (area_change w (wa_unit w) ax cy minor (am_one_right w rm)) xy
  exact area_change w uv (linear _ _ _ _ _ _ ax eu fv xp)
    (linear _ _ _ _ _ _ cy eu fv yq) minor (aq_comm w (am_move w dn am_refl (am_rev mn) am_refl) rm)

end

/-! ## RHProjectionGap -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a i x : X}

theorem compact_square (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o true a x a x i) : ro_real_square Q e o i := by
  obtain ⟨_,_,_,_,ai,prod,xs,vt,sum⟩ := xx
  exact ro_add w (rr_norm w ai prod) (ro_transport w (ro_diag w xs) vt) sum

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHRepeatReading -/
namespace Contact
variable {X : Type} (Q : X → X → Prop)

/-- Move the names in each direction onto themselves. -/
def Motion (H : X → X → Prop) :=
  (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
    ∀ {x u}, H x u → ∀ k, A Q k x ↔ A Q k u

/-- Change both inputs while retaining the whole contact table. -/
def Paired (H G : X → X → Prop) :=
  Motion Q H ∧ Motion Q G ∧ ∀ {x y u v}, H x u → G y v → (Q x y ↔ Q u v)

/-- Compare two cells by applying the same tests to their first inputs. -/
def Match (x y u v : X) :=
  ∀ H G, Paired Q H G → ∀ i j, H x i → H u j → (Q i y ↔ Q j v)

/-- Every live reference comparison is itself the comparison
    of what a detectable cell reports in opposite orders.
    The two readings and the new cell are all internal to Q. -/
def Reproduce (e : X) :=
  ∀ a, A Q e a → (∀ t, ¬ Q a t) ∨
    ∃ x y u v, A Q e u ∧ A Q e v ∧
      Match Q x y e u ∧ Match Q y x e v ∧ Match Q e a v u ∧
      ∃ H G i, Paired Q H G ∧ H y i ∧ Q i x

end Contact

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHBareInput -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile (IntrinsicSum)
open Concise.NativeIncidencePlane (Origin)
variable {X : Type}

/-- Use a diagonal contact to recognize the presentation.
    In its absence read the opposite column. -/
def ContactLevel (Q : X → X → Prop) (x y : X) :=
  ((∃ i, Q i i) ∧ Q x y) ∨
  ((¬ ∃ i, Q i i) ∧ ∃ o n, Origin Q o ∧ IntrinsicSum Q y n o ∧ Q x n)

/-- The response to p is read by moving a single comparison.
    The same change sends u to x and p to v. Only the two contacts
    u with y and v with the test point are inspected. -/
def ContactProduct (Q : X → X → Prop) (x y p z : X) :=
  ∀ t, Q z t ↔ ∃ H G u v, Contact.Paired Q H G ∧
    H u x ∧ H p v ∧ Q u y ∧ Q v t

/-- Apply the two contact products and add each response once.
    This construction has no mark, frame or signed coordinate. -/
def ContactColumn (Q : X → X → Prop) (x y u v : X) :=
  ∃ a b c, ContactProduct Q u y x a ∧ IntrinsicSum Q u a b ∧
    ContactProduct Q x y b c ∧ IntrinsicSum Q b c v

/-- Apply the two crossed products to a point and compare their
    outputs by addition. All four points are arbitrary. -/
def ContactMinor (Q : X → X → Prop) (u v k l p z : X) :=
  ∃ r s t h, ContactProduct Q v l p r ∧ ContactProduct Q u k r s ∧
    ContactProduct Q v k p t ∧ ContactProduct Q u l t h ∧ IntrinsicSum Q h z s

/-- Only contact products, addition and a witnessed contact are
    needed to compare the incoming and outgoing oriented areas. -/
def ContactArea (Q : X → X → Prop) (x y p z : X) :=
  ∃ u v k l i j r s, ContactColumn Q x y u i ∧ ContactColumn Q x y v j ∧
    ContactMinor Q u v k l r s ∧ (∃ a, Q s a) ∧
    ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t

end

/-! ## RHBareLevel -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a i n q t x y : X}
variable {h : X}

/-- The choice between the two cases is decided constructively.
    Every available unit works for the normalized relation. -/
theorem bare_level (w : rw_marked Q e o f M D P) :
    ContactLevel Q e e ∧
    (Equivalent Q (ContactLevel Q) ∨ Equivalent (po_flip Q o) (ContactLevel Q)) := by
  rcases rt_decide w with loop|off
  · have self : ∃ i, Q i i := ⟨e,loop⟩
    exact ⟨.inl ⟨self,loop⟩,.inl (fun _ _ =>
      ⟨fun h => .inl ⟨self,h⟩,fun h => (h.resolve_right (fun a => a.1 self)).2⟩)⟩
  have no : ¬ ∃ i, Q i i := by
    rintro ⟨i,ii⟩
    exact off ((ap_contact ((un_level w).mpr (.inl ii))).mp ii)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have ne := (an_contact w en).resolve_left off
  refine ⟨.inr ⟨no,o,n,ra_origin w,en,w.1 _ _ ne⟩,.inr ?_⟩
  intro x y
  constructor
  · rintro ⟨t,yt,xt⟩
    exact .inr ⟨no,o,t,ra_origin w,yt,xt⟩
  intro h
  obtain ⟨_,_,t,blank,yt,xt⟩ := h.resolve_left (fun q => no q.1)
  exact ⟨t,(ag_rows w am_refl am_refl ((am_is_zero w).mp blank)).mp yt,xt⟩

end

/-! ## RHAxisReadOne -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d s w : X}
variable {K L : X → X → X → Prop}

/-- Normalize a presentation without selecting a unit. On a
    solution this preserves both output graphs at every valid mark. -/
theorem axisread_level (s : rax_solution Q e K L) :
    ContactLevel Q e e ∧ rax_solution (ContactLevel Q) e K L := by
  obtain ⟨o,f,M,D,P,w,left,right⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨loop,side⟩ := bare_level w
  refine ⟨loop,rax_solution_iff.mpr (au_criterion.mpr ?_)⟩
  rcases side with d|d
  · exact au_transfer d ⟨o,f,M,D,P,w,left,right⟩
  exact au_transfer d (hs_flip_fixed w left right)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHRepeatTable -/
namespace Contact
variable {X : Type} (K L : X → X → X → Prop)

/-- Read a single cell in the two orders on either face. -/
def Opposite (u v : X) :=
  ∃ p q, (K p q u ∧ K q p v) ∨ (L p q u ∧ L q p v)

end Contact

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## RHRepeatTest -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j k m p u v x y : X}
variable {h : X}
variable {H G A B : X → X → Prop}

theorem repeat_motion : Contact.Motion Q H ↔ LineMotion Q H := by
  constructor
  · exact fun m => ⟨m.1,m.2.1,fun h k =>
      frame_direction.symm.trans ((m.2.2 h k).trans frame_direction)⟩
  exact fun m => ⟨m.1,m.2.1,fun h k =>
    frame_direction.trans ((m.2.2 h k).trans frame_direction.symm)⟩

theorem repeat_paired : Contact.Paired Q H G ↔ sc_pair Q H G :=
  ⟨fun p => ⟨repeat_motion.mp p.1,repeat_motion.mp p.2.1,p.2.2⟩,
    fun p => ⟨repeat_motion.mpr p.1,repeat_motion.mpr p.2.1,p.2.2⟩⟩

/-- For the two readings taken at e, the cell in the opposite order
    has the same value as the original forward reading. -/
theorem repeat_opposite (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (eu : H e u) (ve : G v e) :
    Contact.Match Q u e e v := by
  intro A B p i j ui ej
  have move := repeat_paired.mp p
  obtain ⟨b,jb⟩ := pair.1.1 j
  have row := comm pair move eu ui ej jb
  exact (row e).trans (pair.2.2 jb ve).symm

/-- Comparing backwards and forwards recovers the reading at the
    endpoint. Only commutation of the paired actions on rows is used. -/
theorem repeat_read (sym : ∀ x y, Q x y → Q y x) (comm : hs_pair_order Q)
    (pair : sc_pair Q H G) (ve : G v e) (ua : H u a) :
    Contact.Match Q e a v u := by
  intro A B p i j ei vj
  obtain ⟨b,jb⟩ := pair.2.1.1 j
  have row := comm (sc_swap sym pair) (repeat_paired.mp p) ve ei vj jb
  exact (row a).trans ((sc_swap sym pair).2.2 jb ua).symm

end

/-! ## RHBareProduct -/
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c p r t u v x y z : X}
variable {h : X}
variable {H G : X → X → Prop}

/-- When the contact level is the unit, the first comparison
    fixes the scale of the second. -/
theorem bare_factor (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) (pair : Contact.Paired Q H G)
    (ux : H u x) (pv : H p v) (uy : Q u y) :
    am_mul Q e o r p v := by
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨c,uc,_⟩ := ap_total w u y
  have ec := ge_touch uc.1 loop ((ap_contact uc).mp uy)
  have h := repeat_paired.mp pair
  have ax := am_of (o:=o) h ea ux
  have ac := am_move w (am_one_right w (ad_axis w ax)) am_refl ec am_refl
  have ar := ap_unique w (ap_linear w uc ax ac) xy
  exact am_move w (am_of h ea pv) ar am_refl am_refl

/-- A contact of the output gives a nonzero multiplier and hence
    a predecessor of x under that very same motion. -/
theorem bare_witness (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) (pz : am_mul Q e o r p z) (zt : Q z t) :
    ∃ H G u v, Contact.Paired Q H G ∧ H u x ∧ H p v ∧ Q u y ∧ Q v t := by
  have nr : ¬ SameRow Q r o :=
    fun h => (am_is_zero w).mpr ((am_zero w pz).mpr (.inl h)) t zt
  rcases pz with ⟨ro,_⟩|⟨H,G,h,er,pz⟩
  · exact (nr ro).elim
  have pair := am_exact w h
  obtain ⟨u,ux⟩ := pair.1.2.1 x
  obtain ⟨a,ua,_⟩ := ap_total w u y
  obtain ⟨b,rb,_⟩ := am_total w xy.1 a
  have br := ap_unique w (ap_linear w ua (am_of pair er ux) rb) xy
  have ae := (am_cancel w nr rb (am_one_right w xy.1)).mpr br
  exact ⟨H,G,u,z,repeat_paired.mpr pair,ux,pz,(ap_contact ua).mpr ((ae e).mpr loop),zt⟩

/-- Reading the whole response needs no chosen scalar label. -/
theorem bare_product (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) :
    ContactProduct Q x y p z ↔ am_mul Q e o r p z := by
  constructor
  · intro all
    obtain ⟨a,pa,_⟩ := am_total w xy.1 p
    have za : SameRow Q z a := by
      intro t
      apply (all t).trans
      refine ⟨?_,bare_witness w loop xy pa⟩
      rintro ⟨_,_,_,_,pair,ux,pv,uy,vt⟩
      have va := am_congr w (bare_factor w loop xy pair ux pv uy) pa am_refl am_refl
      exact (va t).mp vt
    exact am_move w pa am_refl am_refl (am_rev za)
  intro pz t
  refine ⟨bare_witness w loop xy pz,?_⟩
  rintro ⟨_,_,_,_,pair,ux,pv,uy,vt⟩
  have vz := am_congr w (bare_factor w loop xy pair ux pv uy) pz am_refl am_refl
  exact (vz t).mp vt

end

/-! ## RHBareMinor -/
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x z : X}
variable {h : X}

/-- The difference of two composite actions is the action of the
    difference. There is no invertibility hypothesis on either. -/
theorem bare_minor (w : rw_marked Q e o f M D P) (loop : Q e e)
    (uk : ap_value Q e o u k a) (ul : ap_value Q e o u l b)
    (vk : ap_value Q e o v k c) (vl : ap_value Q e o v l d) (minor : hp_minor Q e o a b c d n) :
    ContactMinor Q u v k l p z ↔ am_mul Q e o n p z := by
  have rn := hp_minor_axis w vk.1 vl.1 minor
  obtain ⟨i,j,ad,bc,sum⟩ := minor
  constructor
  · rintro ⟨r,s,t,h,pr,rs,pt,th,add⟩
    have h₁ := am_compose w ad ((bare_product w loop vl).mp pr) ((bare_product w loop uk).mp rs)
    have h₂ := am_compose w bc ((bare_product w loop vk).mp pt) ((bare_product w loop ul).mp th)
    obtain ⟨m,nm,_⟩ := am_total w rn p
    have mz := (an_group w).cancel (ad_right w (an_group w) sum h₂ nm h₁) add am_refl
    exact am_move w nm am_refl am_refl mz
  intro nz
  obtain ⟨r,dr,_⟩ := am_total w vl.1 p
  obtain ⟨t,ct,_⟩ := am_total w vk.1 p
  obtain ⟨s,as',_⟩ := am_total w uk.1 r
  obtain ⟨h,bh,_⟩ := am_total w ul.1 t
  exact ⟨r,s,t,h,(bare_product w loop vl).mpr dr,(bare_product w loop uk).mpr as',
    (bare_product w loop vk).mpr ct,(bare_product w loop ul).mpr bh,
    ad_right w (an_group w) sum (am_compose w bc ct bh) nz (am_compose w ad dr as')⟩

/-- Pairing with an arbitrary point is a linear combination of
    the two coordinate readings. -/
theorem bare_combine (w : rw_marked Q e o f M D P)
    (ek : ap_value Q e o e k s) (fk : ap_value Q e o f k t)
    (xe : ap_value Q e o x e a) (xf : ap_value Q e o x f b)
    (xk : ap_value Q e o x k i) : hp_combine Q e o a b s t i := by
  obtain ⟨l,m,u,rl,_,mf,lu⟩ := av_coordinates w x
  obtain ⟨xl,xm⟩ := ap_coordinates w lu mf rl
  obtain ⟨p,ls,_⟩ := am_total w rl s
  obtain ⟨q,mt,_⟩ := am_total w (ad_axis w mf) t
  obtain ⟨r,pq⟩ := (an_group w).reversible.toProbeSum.total p q
  have xr := ap_add w (ap_linear w ek (am_one_right w rl) ls) (ap_linear w fk mf mt) lu pq
  exact ⟨p,q,am_move w ls (ap_unique w xl xe) am_refl am_refl,
    am_move w mt (ap_unique w xm xf) am_refl am_refl,
    (ag_rows w am_refl am_refl (ap_unique w xr xk)).mp pq⟩

end

/-! ## RHBareProbes -/
section
variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r t u v z : X}
variable {g h : X}

/-- The recovered coordinate area is one instance of the contact
    comparison. This also supplies a pair with nonzero response. -/
theorem bare_basic (w : rw_marked Q e o f M D P) (loop : Q e e)
    (uv : wa Q e f o u v a) :
    ContactMinor Q u v e f p z ↔ am_mul Q e o a p z := by
  obtain ⟨_,_,_,_,m,n,ue,uf,ve,vf,ad,bc,sum⟩ := uv
  exact bare_minor w loop ue uf ve vf ⟨m,n,ad,bc,an_swap w sum⟩

/-- The same multiplier n is used before and after every operation
    for the fixed probes k,l. This includes dependent probes. -/
theorem bare_probes (w : rw_marked Q e o f M D P) (loop : Q e e) (k l : X) :
    ∃ n, Aligned Q e n ∧ ∀ u v a r, wa Q e f o u v a → am_mul Q e o a n r →
      ∀ p z, ContactMinor Q u v k l p z ↔ am_mul Q e o r p z := by
  obtain ⟨g,ek,_⟩ := ap_total w e k
  obtain ⟨h,el,_⟩ := ap_total w e l
  obtain ⟨i,fk,_⟩ := ap_total w f k
  obtain ⟨j,fl,_⟩ := ap_total w f l
  obtain ⟨n,minor⟩ := hp_minor_total w ek.1 el.1 i j
  refine ⟨n,hp_minor_axis w fk.1 fl.1 minor,?_⟩
  intro u v a r uv an p z
  obtain ⟨b,c,d,t,m,q,ue,uf,ve,vf,bt,cd,sum⟩ := uv
  have det : hp_minor Q e o b c d t a := ⟨m,q,bt,cd,an_swap w sum⟩
  obtain ⟨_,uk,_⟩ := ap_total w u k
  obtain ⟨_,ul,_⟩ := ap_total w u l
  obtain ⟨_,vk,_⟩ := ap_total w v k
  obtain ⟨_,vl,_⟩ := ap_total w v l
  exact bare_minor w loop uk ul vk vl
    (hp_two w ek.1 el.1 fk.1 fl.1 (hp_transpose w ve.1 det) minor
      (bare_combine w ek fk ue uf uk) (bare_combine w el fl ue uf ul)
      (bare_combine w ek fk ve vf vk) (bare_combine w el fl ve vf vl) an)

end

/-! ## RHRepeatReverse -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e b c d i j k p u v x y : X}
variable {H G A U V : X → X → Prop}

/-- A positive test in one order supplies a test in the other
    order by transporting contact across its partner. -/
theorem repeat_reverse (sym : ∀ x y, Q x y → Q y x)
    (pair : sc_pair Q H G) (yi : H y i) (ix : Q i x)
    (read : Contact.Match Q x y e u) (ub : H u b) : Q b e := by
  obtain ⟨j,jx⟩ := pair.2.1.2.1 x
  obtain ⟨k,ke⟩ := pair.2.1.2.1 e
  have inv := repeat_paired.mpr (rb_shift_back (sc_swap sym pair))
  have jy := sym _ _ ((pair.2.2 yi jx).mpr ix)
  have ku := (read _ _ inv j k jx ke).mp jy
  exact (pair.2.2 ub ke).mp (sym _ _ ku)

/-- No action on u or v is specified by the return rule. Recover
    both actions by matching contacts on the line through e. -/
theorem repeat_legs (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (eu : Contact.A Q e u) (ev : Contact.A Q e v)
    (left : Contact.Match Q x y e u) (right : Contact.Match Q y x e v)
    (hit : ∃ H G i, Contact.Paired Q H G ∧ H y i ∧ Q i x) :
    ∃ H G, sc_pair Q H G ∧ H e u ∧ G v e := by
  obtain ⟨H,G,i,p,yi,ix⟩ := hit
  have pair := repeat_paired.mp p
  obtain ⟨b,ub⟩ := pair.1.1 u
  obtain ⟨c,ec⟩ := pair.2.1.1 e
  obtain ⟨d,ed⟩ := pair.1.1 e
  have be := repeat_reverse sym pair yi ix left ub
  have dv := (right _ _ p i d yi ed).mp ix
  have dc := (pair.2.2 ed ec).mp loop
  have eb := (pair.1.2.2 ub e).mp (frame_direction.mp eu)
  have vc := (pair.2.1.2.2 ec v).mp (total_aligned_flip (frame_direction.mp ev))
  have bRow := ge_touch (total_aligned_flip eb) be loop
  have cRow := ge_touch (total_aligned_flip vc) (sym _ _ dc) (sym _ _ dv)
  obtain ⟨U,p',us⟩ := ge_saturate pair
  obtain ⟨V,p'',vs⟩ := ge_saturate (sc_swap sym p')
  exact ⟨_,_,rb_shift_back (sc_swap sym p''),us _ _ _ ub bRow,vs _ _ _ ec cRow⟩

end

/-! ## RHReadingRaw -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e a x y u v : X}

/-- Read a cell at the reference row. A nonblank reading requires
    a positive test of the cell. All tests come from Q itself. -/
def RawRead (Q : X → X → Prop) (e x y a : X) : Prop :=
  Contact.A Q e a ∧ Contact.Match Q x y e a ∧
    (Origin Q a ∨ ∃ H G i, Contact.Paired Q H G ∧ H x i ∧ Q i y)

/-- A hit on a reported value rules out the blank alternative in
    the reading that produced it. -/
theorem raw_detect (read : RawRead Q e x y v)
    (hit : ∃ H G i, Contact.Paired Q H G ∧ H v i ∧ Q i u) :
    ∃ H G i, Contact.Paired Q H G ∧ H x i ∧ Q i y := by
  rcases read.2.2 with blank|test
  · obtain ⟨H,G,i,p,vi,iu⟩ := hit
    exact ((sc_origin (repeat_paired.mp p) vi).mp blank u iu).elim
  exact test

/-- The direction consists exactly of the readings of opposite
    readings. Even a blank name occurs, via its own diagonal cell. -/
theorem raw_reproduce (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) :
    Contact.Reproduce Q e ↔ ∀ a, Contact.A Q e a ↔
      ∃ x y u v, RawRead Q e x y u ∧ RawRead Q e y x v ∧ RawRead Q e v u a := by
  constructor
  · intro run a
    refine ⟨?_,fun ⟨_,_,_,_,_,_,read⟩ => read.1⟩
    intro ea
    rcases run a ea with blank|⟨x,y,u,v,eu,ev,xy,yx,read,hit⟩
    · have self : RawRead Q e a a a :=
        ⟨ea,fun _ _ _ i j _ _ =>
          ⟨fun h => (blank i (sym _ _ h)).elim,fun h => (blank j (sym _ _ h)).elim⟩,
          .inl blank⟩
      exact ⟨a,a,a,a,self,self,self⟩
    obtain ⟨H,G,p,hu,gv⟩ := repeat_legs sym loop eu ev xy yx hit
    obtain ⟨z,ez⟩ := p.2.1.1 e
    have g := sc_swap sym p
    have vu : RawRead Q e v u a :=
      ⟨ea,fun A B q i j vi ej => (read A B q j i ej vi).symm,
        .inr ⟨_,_,z,repeat_paired.mpr (sc_join g g),⟨e,gv,ez⟩,sym _ _ ((p.2.2 hu ez).mp loop)⟩⟩
    refine ⟨x,y,u,v,⟨eu,xy,.inr ?_⟩,⟨ev,yx,.inr hit⟩,vu⟩
    obtain ⟨A,B,i,q,yi,ix⟩ := hit
    obtain ⟨j,jx⟩ := q.2.1.2.1 x
    exact ⟨_,_,j,repeat_paired.mpr (rb_shift_back (sc_swap sym (repeat_paired.mp q))),
      jx,sym _ _ ((q.2.2 yi jx).mpr ix)⟩
  intro fixed a ea
  obtain ⟨x,y,u,v,left,right,last⟩ := (fixed a).mp ea
  rcases last.2.2 with blank|hit
  · exact .inl blank
  exact .inr ⟨x,y,u,v,left.1,right.1,left.2.1,right.2.1,
    fun A B q i j ei vj => (last.2.1 A B q j i vj ei).symm,raw_detect right hit⟩

end

/-! ## RHRepeatForce -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e a b p q t u v x y z : X}
variable {g : X}
variable {H G U : X → X → Prop}

/-- Return alone supplies a contact common to a and a second image
    of e. This proof needs just one implication at one paired test. -/
theorem repeat_cell (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (pair : sc_pair Q H G) (eu : H e u) (ve : G v e)
    (read : Contact.Match Q e a v u) (ub : H u b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨z,ez⟩ := pair.2.1.1 e
  obtain ⟨t,zt⟩ := pair.2.1.1 z
  have g := sc_swap sym pair
  have test := read _ _ (repeat_paired.mpr (sc_join g g)) t z ⟨z,ez,zt⟩ ⟨e,ve,ez⟩
  have uz := (pair.2.2 eu ez).mp loop
  exact ⟨t,sym _ _ (test.mpr (sym _ _ uz)),(pair.2.2 ub zt).mp uz⟩

/-- The common contact forces agreement on the entire row.
    Repeated motion and even its endpoint are conclusions. -/
theorem repeat_twice (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (ea : Aligned Q e a) (pair : sc_pair Q H G) (eu : H e u) (ve : G v e)
    (read : Contact.Match Q e a v u) (ub : H u b) : SameRow Q b a := by
  obtain ⟨t,at',bt⟩ := repeat_cell sym loop pair eu ve read ub
  have ae := total_aligned_flip ea
  have ab := (pair.1.2.2 ub a).mp ((pair.1.2.2 eu a).mp ae)
  exact ge_touch (total_aligned_flip ab) bt at'

/-- No frame, arithmetic, root, prescribed origin or decidability. -/
theorem repeat_witness (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H G u v, sc_pair Q H G ∧ H e u ∧ G v e ∧ H u a ∧ Contact.Match Q e a v u := by
  intro a ea
  rcases run a (frame_direction.mpr ea) with zero|⟨x,y,u,v,au,av,xy,yx,read,hit⟩
  · exact .inl zero
  obtain ⟨H,G,pair,eu,ve⟩ := repeat_legs sym loop au av xy yx hit
  obtain ⟨b,ub⟩ := pair.1.1 u
  have row := repeat_twice sym loop ea pair eu ve read ub
  obtain ⟨U,q,sat⟩ := ge_saturate pair
  exact .inr ⟨U,G,u,v,q,sat _ _ _ eu am_refl,ve,sat _ _ _ ub row,read⟩

theorem repeat_roots (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G u, sc_pair Q H G ∧ H e u ∧ H u a := by
  intro a ea
  rcases repeat_witness sym loop run a ea with z|⟨H,G,u,_,p,eu,_,ua,_⟩
  · exact .inl z
  exact .inr ⟨H,G,u,p,eu,ua⟩

theorem repeat_closure (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) : hs_axis_closure Q e :=
  hs_roots_close sym (repeat_roots sym loop run)

end

/-! ## RHContactRadial -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q D : X → X → Prop}
variable {e o f a b d k p t u x y z : X}
variable {g h : X}
variable {H G A B V R : X → X → Prop}

/-- The reference direction is reached by a paired change for each
    live value. This only uses the motion obtained from a comparison. -/
theorem contact_reach (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Aligned Q e a) :
    Origin Q a ∨ ∃ H G, sc_pair Q H G ∧ H e a := by
  rcases repeat_roots sym loop run a ea with z|⟨H,G,u,h,eu,ua⟩
  · exact .inl z
  exact .inr ⟨_,_,sc_join h h,u,eu,ua⟩

/-- Extend placement at a contact of the mark to any row,
    by first carrying a transverse contact to the reference axis.
    This is the argument of SignedShiftPlane with the new axis proof. -/
theorem contact_every (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (x : X) : ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  rcases cover x with ⟨t,ft,xt⟩|ex
  · obtain ⟨y,xy⟩ := rot.1.left x
    obtain ⟨u,tu,_,eu⟩ := rot.1.ray fe ft
    have yu := (rot.1.edge xy tu).mp xt
    obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align eu)).resolve_left
      (fun z => z y (sym _ _ yu))
    have localTurn : ∀ t, Q t e →
        ∃ a V, Bridge Q Q V ∧ V t a ∧ ∃ A B, sc_pair Q A B ∧ A e a := by
      intro t te
      obtain ⟨a,V,g,ta,ea⟩ := turn t te
      exact ⟨a,V,g,ta,(contact_reach sym loop run ea).resolve_left
        (fun z => (g.origin ta).mpr z e te)⟩
    obtain ⟨b,D,d,yb,eb⟩ := lc_touch sym localTurn p h yu
    exact ⟨b,_,bridge_chain rot.1 d,⟨y,xy,yb⟩,eb⟩
  have id : Bridge Q Q Eq := ⟨fun a => ⟨a,rfl⟩,fun a => ⟨a,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  exact ⟨x,Eq,id,rfl,ex⟩

/-- A test that preserves agreement with the blank in every
    nonblank direction can only move x along its own direction. -/
theorem contact_radial (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (lift : ∀ k, ¬ Origin Q k → Same Q k x o → Same Q k y o) :
    Aligned Q x y := by
  obtain ⟨a,V,d,xa,ea⟩ := contact_every sym loop rot fe run cover turn x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have nk : ¬ Origin Q k := fun z => nf ((d.origin kf).mp z)
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have quiet := hs_axis_quiet sym rot fe zero
    (fun h => hs_closure_axes zero sym (repeat_closure sym loop run) h) off ea
  have kx := rr_quiet d.flip kf xa quiet
  have ky : sx_quiet Q k y := by
    have sm := lift k nk (fun t rt =>
      ⟨fun h => (kx t rt h).elim,fun h => (zero t h).elim⟩)
    exact fun t rt yt => zero t ((sm t rt).mp yt)
  have fb := rr_quiet d kf yb ky
  have eb := (cover b).resolve_left (fun ⟨t,ft,bt⟩ => fb t ft bt)
  apply (ir_aligned d xa yb).mpr
  rcases contact_reach sym loop run ea with z|⟨_,_,p,pa⟩
  · exact rw_align (.inr (fun ⟨t,at',_⟩ => z t at'))
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

end

/-! ## RHContactColumn -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b p t u x y z : X}
variable {h : X}
variable {H G R : X → X → Prop}

/-- Reading the unit column after the perpendicular motion decides
    the transverse branch. A silent row is recognized by the two
    readings together. -/
theorem contact_cover (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (read : ∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a)
    (x : X) : (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨a,ea,ya⟩ := read y
  rcases contact_reach sym loop run ea with blank|⟨H,G,p,h⟩
  · have fx := rr_quiet rot.1.flip fe xy (show sx_quiet Q e y from
      fun t et yt => blank t ((ya t et).mp yt))
    obtain ⟨b,eb,xb⟩ := read x
    have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
    have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
    have fb := hs_axis_quiet sym rot fe zero
      (hs_closure_axes zero sym (repeat_closure sym loop run)) off eb
    have row := contact_both sym both ((frame_directional sym).mpr xb) fx fb
    exact .inr (am_along eb (am_rev row))
  obtain ⟨u,eu⟩ := p.2.1.1 e
  have along := (p.2.1.2.2 eu e).mp am_unit
  have yu := ((rw_same sym).mpr ya u (rw_line.mpr along)).mpr ((p.2.2 h eu).mp loop)
  obtain ⟨t,tu⟩ := rot.1.right u
  exact .inl (rw_hit sym (rw_line.mpr ((ir_aligned rot.1 fe tu).mpr along))
    ((rot.1.edge xy tu).mpr yu))

end

/-! ## RHContactForward -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d k m n p q t u v x y z : X}
variable {h : X}
variable {H G R N : X → X → Prop}

/-- A total change preserves forward agreement and leaves one
    reading unchanged. No preimages or backward implications. -/
def ContactForward (Q : X → X → Prop) (f : X) (M : X → X → Prop) :=
  (∀ x, ∃ u, M x u) ∧
  (∀ {k x y u v}, ¬ Origin Q k → M x u → M y v → Same Q k x y → Same Q k u v) ∧
  ∀ {x y}, M x y → Same Q f x y

theorem contact_saturate (m : ContactForward Q f M) :
    ContactForward Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨u,h⟩ := m.1 x
    exact ⟨u,u,h,am_refl⟩
  · rintro k x y u v nk ⟨a,xa,au⟩ ⟨b,yb,bv⟩ h t kt
    exact (au t).symm.trans ((m.2.1 nk xa yb h t kt).trans (bv t))
  rintro x y ⟨z,xz,zy⟩ t ft
  exact (m.2.2 xz t ft).trans (zy t)

/-- Read a forward change in the coordinates of a paired motion.
    Surjectivity of the new change is conditional here. -/
theorem contact_conjugate (sym : ∀ x y, Q x y → Q y x)
    (m : ContactForward Q f M) (p : sc_pair Q H G) :
    let N := fun x y => ∃ a b, H a x ∧ M a b ∧ H b y
    ContactForward Q f N ∧ ((∀ y, ∃ x, M x y) → ∀ y, ∃ x, N x y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := p.1.2.1 x
    obtain ⟨b,ab⟩ := m.1 a
    obtain ⟨y,by'⟩ := p.1.1 b
    exact ⟨y,a,b,ax,ab,by'⟩
  · rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ h
    exact hs_pair_same sym (rb_shift_back p) bu dv
      (m.2.1 nk ab cd (hs_pair_same sym p ax cy h))
  · rintro x y ⟨a,b,ax,ab,by'⟩
    exact hs_pair_same sym (rb_shift_back p) ax by' (m.2.2 ab)
  intro onto y
  obtain ⟨b,by'⟩ := p.1.2.1 y
  obtain ⟨a,ab⟩ := onto b
  obtain ⟨x,ax⟩ := p.1.1 a
  exact ⟨x,a,b,ax,ab,by'⟩

/-- The incoming point n is geometric. Evaluating it gives a blank
    for every such forward change, before the proof of surjectivity. -/
theorem contact_predecessor (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (nf : R n f) (m : ContactForward Q f M) (oe : M o e) (nz : M n z) :
    Origin Q z := by
  obtain ⟨y,fy⟩ := m.1 f
  obtain ⟨x,xy⟩ := rot.1.right y
  have ff := (rot.1.edge fe fe).mpr loop
  have ne : ¬ Origin Q e := fun h => h e loop
  have fo : Same Q e f o := fun t et =>
    ⟨fun h => (hs_perp_line rot fe (rw_align et) h).elim,fun h => (zero t h).elim⟩
  have ye := (m.2.1 ne fy oe fo e (.inl rfl)).mpr loop
  have yf := (m.2.2 fy f (.inl rfl)).mp ff
  have xf := (rot.1.edge xy fe).mpr ye
  have xn := (rot.1.edge xy nf).mpr yf
  have nx : ¬ Origin Q x := fun h => h f xf
  have zy := m.2.1 nx nz fy (rb_shift_meet sym (sym _ _ xn) (sym _ _ xf))
  have silent : sx_quiet Q x z := fun t xt zt =>
    rot.2 x y xy t (total_aligned_flip (rw_align xt)) (sym _ _ ((zy t xt).mp zt))
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have ez := (cover z).resolve_left
    (fun ⟨t,ft,zt⟩ => hs_perp_line rot nf (rw_align ft) ((m.2.2 nz t ft).mpr zt))
  obtain ⟨_,_,p,ep⟩ := (contact_reach sym loop run en).resolve_left (fun h => h x (sym _ _ xn))
  rcases contact_reach sym loop run ez with blank|⟨_,_,q,eq⟩
  · exact blank
  have pair := sc_join (rb_shift_back p) q
  obtain ⟨v,xv⟩ := pair.2.1.1 x
  have zv := (pair.2.2 ⟨e,ep,eq⟩ xv).mp (sym _ _ xn)
  obtain ⟨t,xt,zt⟩ := rw_hit sym (rw_line.mpr ((pair.2.1.2.2 xv x).mp am_unit)) zv
  exact (silent t xt zt).elim

end

/-! ## RHContactRigid -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d i k p t v x y z : X}
variable {h : X}
variable {V R : X → X → Prop}

/-- Preserving agreements forward and fixing the blank and one
    transverse reading is enough. No surjectivity is assumed. -/
theorem contact_rigid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (total : ∀ x, ∃ y, M x y)
    (keep : ∀ {k a b c d}, ¬ Origin Q k → M a c → M b d → Same Q k a b → Same Q k c d)
    (oo : M o o) (along : ∀ {a b}, M a b → Same Q f a b)
    (xy : M x y) : SameRow Q x y := by
  have radial {a b : X} (h : M a b) : Aligned Q a b :=
    contact_radial sym loop zero rot fe run cover turn (fun _ nk => keep nk h oo)
  have fixed {a b : X} (h : M a b) (hit : ∃ t, Radial Q f t ∧ Q a t) : SameRow Q a b := by
    obtain ⟨t,ft,at'⟩ := hit
    exact ge_touch (radial h) at' ((along h t ft).mp at')
  rcases cover x with hit|ex
  · exact fixed xy hit
  rcases contact_reach sym loop run ex with blank|⟨_,_,p,px⟩
  · intro t
    have nt : Q y t → ¬ Origin Q t := fun h z => z y (sym _ _ h)
    have silent : Same Q t x o := fun i _ =>
      ⟨fun h => (blank i h).elim,fun h => (zero i h).elim⟩
    exact ⟨fun h => (blank t h).elim,fun h =>
      (zero t ((keep (nt h) xy oo silent t (.inl rfl)).mp h)).elim⟩
  obtain ⟨v,fv⟩ := total f
  have ff := (rot.1.edge fe fe).mpr loop
  have row := fixed fv ⟨f,.inl rfl,ff⟩
  rcases rw_line.mpr (radial xy) with same|apart
  · exact same
  have fx : Aligned Q f x := by
    apply rw_align
    right
    rintro ⟨t,ft,xt⟩
    have nt : ¬ Origin Q t := fun z => z x (sym _ _ xt)
    have same := keep nt fv xy (rb_shift_meet sym ft xt)
    exact apart ⟨t,xt,(same t (.inl rfl)).mp ((row t).mp ft)⟩
  exact False.elim (rot.2 f e fe e
    (total_aligned_flip ((p.1.2.2 px f).mpr fx)) loop)

end

/-! ## RHContactInverse -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a k p q r s t u v x y z : X}
variable {V R N : X → X → Prop}

/-- Two changes preserving the transverse reading and carrying the
    blank around a cycle compose to the identity on every row. -/
theorem contact_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (ma : ∀ x, ∃ y, M x y) (na : ∀ x, ∃ y, N x y)
    (mp : ∀ {k x y u v}, ¬ Origin Q k → M x u → M y v → Same Q k x y → Same Q k u v)
    (np : ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v)
    (mf : ∀ {x y}, M x y → Same Q f x y) (nf : ∀ {x y}, N x y → Same Q f x y)
    (oa : M o a) (ao : N a o) (xy : M x y) (yz : N y z) : SameRow Q x z := by
  refine contact_rigid (M:=Chain M N) sym loop zero rot fe run cover turn ?_ ?_
    ⟨a,oa,ao⟩ ?_ ⟨y,xy,yz⟩
  · intro u
    obtain ⟨v,uv⟩ := ma u
    obtain ⟨w,vw⟩ := na v
    exact ⟨w,v,uv,vw⟩
  · rintro _ _ _ _ _ nk ⟨_,p,q⟩ ⟨_,r,s⟩ same
    exact np nk q s (mp nk p r same)
  rintro x y ⟨_,p,q⟩ t ft
  exact (mf p t ft).trans (nf q t ft)

end

/-! ## RHContactReverse -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b i j k m n p q r t u v x y z : X}
variable {h : X}
variable {H A V R N : X → X → Prop}

/-- Preimages and reflection of every reading are forced. Only
    names of the same row are added to the output relation. -/
theorem contact_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (m : ContactForward Q f M) (oe : M o e) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  let A := fun x y => ∃ z, M x z ∧ SameRow Q z y
  have p : ContactForward Q f A := contact_saturate m
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,pair,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨H,q,sat⟩ := ge_saturate pair
  obtain ⟨r,orr⟩ := pair.1.1 o
  have zr := (sc_origin pair orr).mp zero
  have oo := sat o r o orr (fun t => ⟨fun h => (zr t h).elim,fun h => (zero t h).elim⟩)
  let N := fun x y => ∃ a b, H a x ∧ A a b ∧ H b y
  obtain ⟨b,surj⟩ := contact_conjugate sym p q
  have on' : N o n := ⟨o,e,oo,⟨e,oe,am_refl⟩,sat _ _ _ h am_refl⟩
  obtain ⟨z,nz⟩ := m.1 n
  have blank := contact_predecessor sym loop zero rot fe run cover nf m oe nz
  have no : A n o := ⟨z,nz,fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩
  have id {x y z} (xy : N x y) (yz : A y z) : SameRow Q x z :=
    contact_cancel sym loop zero rot fe run cover turn b.1 p.1 b.2.1 p.2.1 b.2.2 p.2.2 on' no xy yz
  have onto : ∀ y, ∃ x, A x y := by
    intro y
    obtain ⟨x,yx⟩ := b.1 y
    obtain ⟨u,xu⟩ := m.1 x
    exact ⟨x,u,xu,am_rev (id yx ⟨u,xu,am_refl⟩)⟩
  refine ⟨⟨p.1,onto,?_⟩,p.2.2⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.1 nk xu yv,?_⟩
  intro same
  obtain ⟨i,ix⟩ := surj onto x
  obtain ⟨j,jy⟩ := surj onto y
  exact b.2.1 nk ix jy (fun t kt =>
    (id ix xu t).trans ((same t kt).trans (id jy yv t).symm))

/-- A one-way change suffices for the earlier frame theorem. -/
theorem contact_forward_frame (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (m : ContactForward Q f M) (oe : M o e) : ∃ o f R N, hs_frame_input Q e o f R N :=
  ⟨o,f,R,_,⟨sym,zero,.inl loop,rot,fe,
    contact_reverse sym loop zero rot fe run cover turn m oe,⟨e,oe,am_refl⟩,cover,turn⟩,repeat_closure sym loop run⟩

end

/-! ## RHEarlyAdd -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q M : X → X → Prop}
variable {o f a b c d i k m n p q s t u v x y z : X}
variable {g h : X}
variable {H G N : X → X → Prop}

/-- Add along the reference axis by using the same slide on the
    blank and on the input. The input can be off the axis. -/
def AxisSum (Q : X → X → Prop) (f o a x u : X) :=
  ∃ M, Slide Q f M ∧ M o a ∧ M x u

theorem axis_slide_sat (m : Slide Q f M) :
    Slide Q f (fun x y => ∃ z, M x z ∧ SameRow Q z y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := m.toParallel.total x
    exact ⟨y,y,xy,am_refl⟩
  · intro y
    obtain ⟨x,xy⟩ := m.toParallel.onto y
    exact ⟨x,y,xy,am_refl⟩
  · rintro k x y u v nk ⟨a,xa,au⟩ ⟨b,yb,bv⟩
    exact (m.toParallel.compare nk xa yb).trans
      ⟨fun h t kt => (au t).symm.trans ((h t kt).trans (bv t)),
       fun h t kt => (au t).trans ((h t kt).trans (bv t).symm)⟩
  rintro x y ⟨a,xa,ay⟩ t ft
  exact (m.along xa t ft).trans (ay t)

theorem axis_slide_back (m : Slide Q f M) : Slide Q f (fun x y => M y x) :=
  ⟨parallel_reverse m.toParallel,fun h t ft => (m.along h t ft).symm⟩

theorem axis_slide_chain (m : Slide Q f M) (n : Slide Q f N) :
    Slide Q f (fun x z => ∃ y, M x y ∧ N y z) := by
  refine ⟨chain_parallel m.toParallel n.toParallel,?_⟩
  rintro x z ⟨y,xy,yz⟩ t ft
  exact (m.along xy t ft).trans (n.along yz t ft)

theorem axis_sum_left (o f x : X) : AxisSum Q f o o x x := by
  refine ⟨Eq,⟨⟨fun y => ⟨y,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩,?_⟩,rfl,rfl⟩
  · rintro _ _ _ _ _ _ rfl rfl
    exact Iff.rfl
  rintro _ _ rfl _ _
  exact Iff.rfl

theorem axis_sum_move (sym : ∀ x y, Q x y → Q y x) (h : AxisSum Q f o a x u)
    (ab : SameRow Q a b) (xy : SameRow Q x y) (uv : SameRow Q u v) :
    AxisSum Q f o b y v := by
  obtain ⟨M,m,oa,xu⟩ := h
  obtain ⟨z,yz⟩ := m.toParallel.total y
  have uz := pmx_row sym (pmx_of m.toParallel) xu yz xy
  exact ⟨_,axis_slide_sat m,⟨a,oa,ab⟩,z,yz,am_trans (am_rev uz) uv⟩

/-- Paired changes pull back every comparison before and after the
    slide, so they transport the addition rule. -/
theorem axis_slide_pair (sym : ∀ x y, Q x y → Q y x) (m : Slide Q f M)
    (p : sc_pair Q H G) :
    Slide Q f (fun x y => ∃ a b, H a x ∧ M a b ∧ H b y) := by
  have fw : ContactForward Q f M :=
    ⟨m.toParallel.total,fun nk h g => (m.toParallel.compare nk h g).mp,m.along⟩
  obtain ⟨s,onto⟩ := contact_conjugate sym fw p
  refine ⟨⟨s.1,onto m.toParallel.onto,?_⟩,s.2.2⟩
  rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩
  exact ⟨s.2.1 nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩,
    fun h => hs_pair_same sym (rb_shift_back p) ax cy
      ((m.toParallel.compare nk ab cd).mpr (hs_pair_same sym p bu dv h))⟩

theorem axis_sum_pair (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (p : sc_pair Q H G) (h : AxisSum Q f o a x u) (ab : H a b) (xy : H x y) (uv : H u v) :
    AxisSum Q f o b y v := by
  obtain ⟨M,m,oa,xu⟩ := h
  obtain ⟨C,q,sat⟩ := ge_saturate p
  obtain ⟨t,ot⟩ := p.1.1 o
  have z := (sc_origin p ot).mp zero
  have oo := sat o t o ot (fun i => ⟨fun k => (z i k).elim,fun k => (zero i k).elim⟩)
  exact ⟨_,axis_slide_pair sym m q,
    ⟨o,a,oo,oa,sat _ _ _ ab am_refl⟩,x,u,sat _ _ _ xy am_refl,xu,sat _ _ _ uv am_refl⟩

end

/-! ## RHEarlyConjMove -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b c d i j k l m p q t u v x y z : X}
variable {L : X → X → X → Prop} {h : X}
variable {H G R N : X → X → Prop}

/-- The perpendicular motion changes a paired scale to the inverse
    of its partner. This identity holds on every row. -/
theorem early_conj_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (h : sc_pair Q H G) (xa : H x a) (xt : R x t) (au : R a u) (bt : G b t) :
    SameRow Q u b := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun v ev => hs_perp_line rot fe (rw_align ev))
  have axes : ∀ {v}, Aligned Q e v → SameRow Q o v ∨ ∃ L J, pmv_pair Q L J ∧ L e v :=
    fun hv => hs_closure_axes zero sym (repeat_closure sym loop run) hv
  intro i
  obtain ⟨j,ij⟩ := h.1.1 i
  have eq := (h.2.2 ij bt).trans (hs_pencil_balance sym rot fe zero slide oe axes off h ij xa xt au)
  exact ⟨fun q => sym _ _ (eq.mpr (sym _ _ q)),fun q => sym _ _ (eq.mp (sym _ _ q))⟩

/-- A live contact of p with the unit separates all points on the
    reference direction by their readings along p. -/
theorem early_conj_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ep : Q e p)
    (ex : Aligned Q e x) (ey : Aligned Q e y) (read : Same Q p x y) : SameRow Q x y := by
  rcases contact_reach sym loop run ex with zx|⟨_,_,h,k⟩
  · rcases contact_reach sym loop run ey with zy|⟨_,_,h,k⟩
    · exact fun t => ⟨fun q => (zx t q).elim,fun q => (zy t q).elim⟩
    obtain ⟨t,pt⟩ := h.2.1.1 p
    have hit := (h.2.2 k pt).mp ep
    have same := (rw_same sym).mpr read t (rw_line.mpr ((h.2.1.2.2 pt p).mp am_unit))
    exact (zx t (same.mpr hit)).elim
  obtain ⟨t,pt⟩ := h.2.1.1 p
  have hit := (h.2.2 k pt).mp ep
  have same := (rw_same sym).mpr read t (rw_line.mpr ((h.2.1.2.2 pt p).mp am_unit))
  have xy := total_aligned_flip ((h.1.2.2 k y).mp (total_aligned_flip ey))
  exact ge_touch xy hit (same.mp hit)

/-- Pull back a common axial reading through a slide. The two
    preimages are silent along e. Turning them back puts both on
    the reference direction, where p separates them. -/
theorem early_two_reads (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (oa : M o a) (ax : Same Q e a x) (ay : Same Q e a y)
    (pd : R p d) (ep : Q e p) (dxy : Same Q d x y) : SameRow Q x y := by
  have ne : ¬ Origin Q e := fun h => h e loop
  have nd : ¬ Origin Q d := fun h => (rot.1.origin pd).mpr h e (sym _ _ ep)
  obtain ⟨i,ix⟩ := m.toParallel.onto x
  obtain ⟨j,jy⟩ := m.toParallel.onto y
  obtain ⟨u,ui⟩ := rot.1.right i
  obtain ⟨v,vj⟩ := rot.1.right j
  have axis {b c z : X} (bc : R b c) (cz : M c z) (az : Same Q e a z) : Aligned Q e b := by
    have oc := (m.toParallel.compare ne oa cz).mpr az
    have quiet := rr_quiet rot.1.flip fe bc (fun t et ct => zero t ((oc t et).mpr ct))
    exact (cover b).resolve_left (fun ⟨t,ft,bt⟩ => quiet t ft bt)
  have uv := hs_turn_same rot.1.flip pd ui vj ((m.toParallel.compare nd ix jy).mpr dxy)
  have row := early_conj_line sym loop run ep (axis ui ix ax) (axis vj jy ay) uv
  apply pmx_row sym (pmx_of m.toParallel) ix jy
  intro t
  obtain ⟨l,lt⟩ := rot.1.right t
  exact (rot.1.edge ui lt).symm.trans ((row l).trans (rot.1.edge vj lt))

end

/-! ## RHEarlyConjSilent -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f d j k p q r t u v x y z : X}
variable {L : X → X → X → Prop} {h : X}
variable {U V R : X → X → Prop}

/-- At a point contacting e, any live point on the same line has
    a contact along e. Pull that contact back to the unit to find a
    paired change carrying x to the point, up to its row. -/
theorem early_line_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (xt : Aligned Q x t) (live : ¬ Origin Q t) :
    ∃ U V, sc_pair Q U V ∧ U x t := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun u eu => hs_perp_line rot fe (rw_align eu))
  have axes : ∀ {v}, Aligned Q e v → SameRow Q o v ∨ ∃ L J, pmv_pair Q L J ∧ L e v :=
    fun hv => hs_closure_axes zero sym (repeat_closure sym loop run) hv
  rcases hs_axis_split sym rot fe zero axes off cover t with ⟨k,ek,tk⟩|quiet
  · obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align ek)).resolve_left
      (fun z => z t (sym _ _ tk))
    obtain ⟨y,yt⟩ := p.2.1.2.1 t
    have ye := (p.2.2 h yt).mpr (sym _ _ tk)
    have along := (p.2.1.2.2 yt x).mpr xt
    have xy := ge_touch along xe (sym _ _ ye)
    obtain ⟨z,xz⟩ := p.2.1.1 x
    have q := sc_swap sym p
    obtain ⟨_,r,sat⟩ := ge_saturate q
    exact ⟨_,_,r,sat _ _ _ xz (rw_pair_congr q xz yt xy)⟩
  obtain ⟨u,ut⟩ := rot.1.right t
  have fu := rr_quiet rot.1.flip fe ut quiet
  have eu := (cover u).resolve_left (fun ⟨v,fv,uv⟩ => fu v fv uv)
  obtain ⟨U,_,p,h⟩ := (contact_reach sym loop run eu).resolve_left
    (fun z => live ((rot.1.origin ut).mp z))
  obtain ⟨d,ed⟩ := rot.1.left e
  have move : ir_push R U d t := ⟨e,u,ed,ut,h⟩
  have xd := ((ir_pair rot.1 p).1.2.2 move x).mpr xt
  exact (hs_perp_line rot ed (total_aligned_flip xd) (sym _ _ xe)).elim

/-- On a unit contact, a blank diagonal report means that the
    entire line is silent. This conclusion needs no placement. -/
theorem early_diag_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (read : RawRead Q e x x o) : Same Q x x o := by
  intro t xt
  refine ⟨?_,fun q => (zero t q).elim⟩
  intro q
  obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt)
    (fun z => z x (sym _ _ q))
  obtain ⟨j,ej⟩ := p.1.1 e
  have jo := (read.2.1 _ _ (repeat_paired.mpr p) t j h ej).mp (sym _ _ q)
  exact (zero j (sym _ _ jo)).elim

end

/-! ## RHEarlyConjSquare -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j k l m n p q r s t u v x y z : X}
variable {h : X}
variable {H G U R N : X → X → Prop}

/-- Two perpendicular changes commute with every paired scale.
    Passing through the first turn changes the scale to the inverse
    partner. Passing through the second restores it. -/
theorem early_conj_twice (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (h : sc_pair Q H G) (xy : R x y) (yz : R y z)
    (xu : H x u) (uv : R u v) (va : R v a) (zb : H z b) :
    SameRow Q a b := by
  obtain ⟨p,py⟩ := h.2.1.2.1 y
  obtain ⟨q,pq⟩ := rot.1.left p
  have vp := early_conj_motion sym loop zero rot fe slide oe run h xu xy uv py
  have qb := early_conj_motion sym loop zero rot fe slide oe run
    (rb_shift_back (sc_swap sym h)) py yz pq zb
  intro t
  obtain ⟨s,st⟩ := rot.1.right t
  exact (rot.1.edge va st).symm.trans ((vp s).trans ((rot.1.edge pq st).trans (qb t)))

/-- The scale sending e to its double turn also sends the incoming
    point n to e. Apply it to the reversed slide to obtain another
    unit slide. The two predecessors must have the same row. -/
theorem early_square_mark (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (nf : R n f) (ed : R e d) (da : R d a) : SameRow Q n a := by
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have zn : ¬ Origin Q n := fun z => (rot.1.origin fe).mp ((rot.1.origin nf).mp z) e loop
  obtain ⟨U,_,p,move⟩ := (contact_reach sym loop run en).resolve_left zn
  have pushed := ir_pair rot.1 p
  have df := (pushed.1.2.2 (show ir_push R U d f from ⟨e,n,ed,nf,move⟩) f).mpr am_unit
  have ea := (ir_aligned rot.1 fe da).mp df
  have za : ¬ Origin Q a := fun z => (rot.1.origin ed).mpr ((rot.1.origin da).mpr z) e loop
  obtain ⟨_,_,h,eh⟩ := (contact_reach sym loop run ea).resolve_left za
  obtain ⟨b,nb⟩ := h.1.1 n
  obtain ⟨u,bu⟩ := rot.1.left b
  obtain ⟨v,uv⟩ := rot.1.left u
  have va := early_conj_twice sym loop zero rot fe slide oe run h nf fe nb bu uv eh
  have be : SameRow Q b e := by
    intro t
    obtain ⟨i,ti⟩ := rot.1.left t
    obtain ⟨j,ij⟩ := rot.1.left i
    exact (rot.1.edge bu ti).trans ((rot.1.edge uv ij).trans
      ((va j).trans ((rot.1.edge da ij).symm.trans (rot.1.edge ed ti).symm)))
  obtain ⟨l,lo⟩ := slide.toParallel.onto o
  have nl := hs_slide_preimage sym rot fe zero slide oe lo nf
  have sum : AxisSum Q f o n e o :=
    axis_sum_move sym ⟨_,axis_slide_back slide,lo,oe⟩ (am_rev nl) am_refl am_refl
  obtain ⟨r,orr⟩ := h.1.1 o
  have zr := (sc_origin h orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun k => (zr t k).elim,fun k => (zero t k).elim⟩
  obtain ⟨_,m,om,ao⟩ := axis_sum_move sym (axis_sum_pair sym zero h sum nb eh orr) be am_refl ro
  exact hs_slide_preimage sym rot fe zero m om ao nf

end

/-! ## RHEarlyConjPeriod -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l n p q s t u v x y z : X}
variable {h : X}
variable {R N : X → X → Prop}

theorem early_turn_rows (rot : hs_perp_motion Q R) (xu : R x u) (yv : R y v)
    (xy : SameRow Q x y) : SameRow Q u v := by
  intro t
  obtain ⟨s,st⟩ := rot.1.right t
  exact (rot.1.edge xu st).symm.trans ((xy s).trans (rot.1.edge yv st))

/-- The orbit n, f, e, d, a closes because n and a are both
    predecessors of the unit slide. Two turns commute with every
    scale, so four turns fix the entire reference direction. -/
theorem early_four_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ex : Aligned Q e x) (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) :
    SameRow Q x v := by
  rcases contact_reach sym loop run ex with zx|⟨_,_,h,k⟩
  · have zz := (rot.1.origin yz).mp ((rot.1.origin xy).mp zx)
    have zv := (rot.1.origin uv).mp ((rot.1.origin zu).mp zz)
    exact fun t => ⟨fun q => (zx t q).elim,fun q => (zv t q).elim⟩
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨d,ed⟩ := rot.1.left e
  obtain ⟨a,da⟩ := rot.1.left d
  have na := early_square_mark sym loop zero rot fe slide oe run cover nf ed da
  obtain ⟨b,nb⟩ := h.1.1 n
  obtain ⟨c,ac⟩ := h.1.1 a
  have zc := early_conj_twice sym loop zero rot fe slide oe run h ed da k xy yz ac
  have bz := am_trans (rw_pair_congr h nb ac na) (am_rev zc)
  obtain ⟨p,bp⟩ := rot.1.left b
  obtain ⟨q,pq⟩ := rot.1.left p
  have qx := early_conj_twice sym loop zero rot fe slide oe run h nf fe nb bp pq k
  exact am_trans (am_rev qx) (early_turn_rows rot pq uv (early_turn_rows rot bp zu bz))

theorem early_four_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) : Same Q e x v := by
  intro t et
  obtain ⟨i,ti⟩ := rot.1.left t
  obtain ⟨j,ij⟩ := rot.1.left i
  obtain ⟨k,jk⟩ := rot.1.left j
  obtain ⟨l,kl⟩ := rot.1.left k
  have tl := early_four_axis sym loop zero rot fe slide oe run cover (rw_align et) ti ij jk kl
  have first := (rot.1.edge xy ti).trans (rot.1.edge yz ij)
  have last := (rot.1.edge zu jk).trans (rot.1.edge uv kl)
  exact first.trans (last.trans (rw_column sym tl).symm)

/-- Four perpendicular turns restore every row, even before any
    diagonal or placement requirement is imposed. -/
theorem early_four_turns (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (xy : R x y) (yz : R y z) (zu : R z u) (uv : R u v) : SameRow Q x v := by
  obtain ⟨b,vb⟩ := rot.1.left v
  have first := early_four_read sym loop zero rot fe slide oe run cover xy yz zu uv
  have next := early_four_read sym loop zero rot fe slide oe run cover yz zu uv vb
  exact both x v ((frame_directional sym).mpr first)
    ((frame_directional sym).mpr (hs_turn_same rot.1.flip fe xy vb next))

end

/-! ## RHEarlyCorner -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b d i j l m p q r s t u v x y z : X}
variable {L : X → X → X → Prop} {h : X}
variable {H G A B U V R N : X → X → Prop}

/-- If the square root of the double perpendicular turn agrees
    with its inverse partner at the mark, it coincides with the
    perpendicular turn on this one translated point, up to rows.
    Every diagonal test there must then miss. -/
theorem early_root_corner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (da : R d a) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (ei : H e i) (ia : H i a) (je : G j e)
    (fb : H f b) (bx : N b x) :
    Q x e ∧ (SameRow Q i j → RawRead Q e x x o) := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have ob : Same Q e o b := by
    have qb := oc_quiet sym h fb (fun t et => hs_perp_line rot fe (rw_align et))
    exact fun t et => ⟨fun q => (zero t q).elim,fun q => (qb t et q).elim⟩
  have ex := (slide.toParallel.compare ne oe bx).mp ob
  refine ⟨(ex e (.inl rfl)).mp loop,?_⟩
  intro ij
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {u}, Aligned Q e u → SameRow Q o u ∨ ∃ L J, pmv_pair Q L J ∧ L e u :=
    fun hu => hs_closure_axes zero sym (repeat_closure sym loop run) hu
  obtain ⟨p,bp⟩ := rot.1.left b
  have pi := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij fb fe bp ei
  obtain ⟨r,br⟩ := h.1.1 b
  obtain ⟨s,rs⟩ := rot.1.left r
  obtain ⟨l,pl⟩ := h.1.1 p
  have sl := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij br bp rs pl
  have la := rw_pair_congr h pl ia pi
  have dr : SameRow Q d r := by
    intro t
    obtain ⟨u,tu⟩ := rot.1.left t
    exact (rot.1.edge da tu).trans (((sl u).trans (la u)).symm.trans (rot.1.edge rs tu).symm)
  obtain ⟨v,xv⟩ := rot.1.left x
  obtain ⟨y,yv⟩ := h.1.2.1 v
  have pv := hs_turn_same rot.1 fe bp xv (slide.along bx)
  have ey : Same Q e e y :=
    hs_pair_same sym h ei yv (fun t et => (pi t).symm.trans (pv t et))
  have dv := rsl_read sym m df (hs_turn_same rot.1 ed ed xv ex)
  have by' : Same Q f b y :=
    hs_pair_same sym h br yv (fun t ft => (dr t).symm.trans (dv t ft))
  have xy := hs_corner_row sym rot fe zero slide oe am_unit loop cover ed m df h fb bx ey by'
  refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩
  intro U V pair u z xu _
  have line := ((repeat_paired.mp pair).1.2.2 xu x).mp am_unit
  obtain ⟨t,ut,tx⟩ := total_aligned_flip line
  have uy : Aligned Q u y := ⟨t,ut,fun q => (tx q).trans (xy q)⟩
  have miss := hs_perp_line rot xv (total_aligned_flip ((h.1.2.2 yv u).mp uy))
  exact ⟨fun q => (miss (sym _ _ q)).elim,fun q => (zero z (sym _ _ q)).elim⟩

end

/-! ## RHLiftAxes -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f a k p t u x y z : X}
variable {h : X}
variable {H G A R : X → X → Prop}

/-- Paired changes reach the live tests in the second direction
    by transport from the first. -/
theorem lift_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (ft : Contact.A Q f t) : Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t := by
  obtain ⟨u,tu⟩ := rot.1.left t
  have eu := (ir_aligned rot.1 fe tu).mp (frame_direction.mp ft)
  rcases contact_reach sym loop run eu with z|⟨_,_,p,h⟩
  · exact .inl ((rot.1.origin tu).mpr z)
  exact .inr ⟨_,_,ir_pair rot.1.flip p,e,u,fe,tu,h⟩

/-- Projecting onto a direction generated from a self-contact
    distinguishes silence from a witnessed contact there. -/
theorem lift_split (loop : Q k k)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t)
    (project : ∀ x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) (x : X) :
    sx_quiet Q k x ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  obtain ⟨a,ka,xa⟩ := project x
  rcases reach a ka with z|⟨_,_,p,h⟩
  · exact .inl fun t kt xt => z t ((xa t (frame_direction.mpr (rw_align kt))).mp xt)
  obtain ⟨t,kt⟩ := p.2.1.1 k
  have along := frame_direction.mpr ((p.2.1.2.2 kt k).mp am_unit)
  exact .inr ⟨t,along,(xa t along).mpr ((p.2.2 h kt).mp loop)⟩

end

/-! ## RHLiftTravel -/
section
open Concise.NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q M : X → X → Prop}
variable {e o f a b k l m n p q r s t u v x y z : X}
variable {h : X}
variable {H G U V R T : X → X → Prop}

/-- On blank rows saturation of the identity provides a change. -/
theorem lift_blanks (za : Origin Q a) (zb : Origin Q b) :
    ∃ T, ContactForward Q f T ∧ T a b := by
  have id : ContactForward Q f Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ _ _ rfl rfl h
      exact h
    rintro _ _ rfl _ _
    exact Iff.rfl
  exact ⟨_,contact_saturate id,a,rfl,fun t =>
    ⟨fun q => (za t q).elim,fun q => (zb t q).elim⟩⟩

/-- Saturating a paired change allows the blank to retain its name. -/
theorem lift_keep_blank (zero : Origin Q o) (p : sc_pair Q H G) (ab : H a b) :
    ∃ U, sc_pair Q U G ∧ U a b ∧ U o o := by
  obtain ⟨_,q,sat⟩ := ge_saturate p
  obtain ⟨z,oz⟩ := p.1.1 o
  have blank := (sc_origin p oz).mp zero
  exact ⟨_,q,sat _ _ _ ab am_refl,sat _ _ _ oz fun t =>
    ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩⟩

/-- Start at the blank and conjugate the unit step to reach a given
    point. No inverse shift or addition law has been assumed. -/
theorem lift_leave (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (m : ContactForward Q f M) (oe : M o e) (eb : Aligned Q e b) :
    ∃ T, ContactForward Q f T ∧ T o b := by
  rcases contact_reach sym loop run eb with z|⟨_,_,p,h⟩
  · exact lift_blanks zero z
  obtain ⟨_,q,k,oo⟩ := lift_keep_blank zero p h
  exact ⟨_,(contact_conjugate sym m q).1,o,e,oo,oe,k⟩

/-- The preimage of the transverse mark goes to a blank. Use its
    paired changes to reach that blank from any axial point. -/
theorem lift_arrive (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) (ea : Aligned Q e a) :
    ∃ T, ContactForward Q f T ∧ T a o := by
  rcases contact_reach sym loop run ea with z|⟨_,_,p,h⟩
  · exact lift_blanks z zero
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left
    (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,q,k⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨_,r',na,oo⟩ := lift_keep_blank zero (sc_join (rb_shift_back q) p)
    (a:=n) (b:=a) ⟨e,k,h⟩
  obtain ⟨v,nv⟩ := m.1 n
  have z := contact_predecessor sym loop zero rot fe run cover nf m oe nv
  have vo : SameRow Q v o := fun t =>
    ⟨fun vt => (z t vt).elim,fun ot => (zero t ot).elim⟩
  exact ⟨_,(contact_conjugate sym (contact_saturate m) r').1,n,o,na,⟨v,nv,vo⟩,oo⟩

/-- Two forward changes suffice to travel between arbitrary points
    on the unit direction while preserving agreement on every live one. -/
theorem lift_travel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : ContactForward Q f M) (oe : M o e) :
    ∀ a b, Aligned Q e a → Aligned Q e b →
      ∃ T, ContactForward Q f T ∧ T a b := by
  intro a b ea eb
  obtain ⟨U,left,ao⟩ := lift_arrive sym loop run rot fe zero cover m oe ea
  obtain ⟨V,right,ob⟩ := lift_leave sym loop run zero m oe eb
  refine ⟨Chain U V,⟨?_,?_,?_⟩,o,ao,ob⟩
  · intro x
    obtain ⟨u,xu⟩ := left.1 x
    obtain ⟨v,uv⟩ := right.1 u
    exact ⟨v,u,xu,uv⟩
  · rintro _ _ _ _ _ nk ⟨_,l,r⟩ ⟨_,s,t⟩ h
    exact right.2.1 nk r t (left.2.1 nk l s h)
  rintro _ _ ⟨_,l,r⟩ t ft
  exact (left.2.2 l t ft).trans (right.2.2 r t ft)

end

/-! ## RHLocalAnchor -/
section
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o f a b c d i j k l p r t u v x y z : X}
variable {h : X}
variable {A R : X → X → Prop}

/-- A local reading diagram. The first axis gives a, its reading at
    the common contact d gives b on the other axis. Crossing b with
    the unit gives c. Read c back at d on the first axis to get u.
    The two final readings of z are then prescribed. -/
def LocalAnchor (Q : X → X → Prop) (e f d x z : X) :=
  Contact.Agree Q f x z ∧
    ∃ a b c u, Contact.A Q e a ∧ Contact.Agree Q e x a ∧
      Contact.A Q f b ∧ Contact.Agree Q d a b ∧
      Q c e ∧ Contact.Agree Q f b c ∧
      Contact.A Q e u ∧ Contact.Agree Q d u c ∧ Contact.Agree Q e z u

/-- The second axis also has its rows distinguished by any one
    direction meeting its mark. Pull the readings onto the first axis. -/
theorem local_other_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (df : Q d f) (fx : Contact.A Q f x) (fy : Contact.A Q f y)
    (same : Contact.Agree Q d x y) : SameRow Q x y := by
  obtain ⟨p,dp⟩ := rot.1.left d
  obtain ⟨u,xu⟩ := rot.1.left x
  obtain ⟨v,yv⟩ := rot.1.left y
  have uv := early_conj_line sym loop run ((rot.1.edge fe dp).mp (sym _ _ df))
    ((ir_aligned rot.1 fe xu).mp (frame_direction.mp fx))
    ((ir_aligned rot.1 fe yv).mp (frame_direction.mp fy))
    (hs_turn_same rot.1 dp xu yv ((frame_directional sym).mp same))
  exact (ir_push_row rot.1 xu yv).mpr uv

/-- Each corner lies in the same row. The local diagram is independent
    of that row's name, even before a forward change is available. -/
theorem local_corner (sym : ∀ x y, Q x y → Q y x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (de : Q d e) (df : Q d f) (pe : Q p e) (pf : Q p f) :
    SameRow Q d p :=
  both d p ((frame_directional sym).mpr (rb_shift_meet sym de pe))
    ((frame_directional sym).mpr (rb_shift_meet sym df pf))

theorem local_rename (dp : SameRow Q d p) (h : LocalAnchor Q e f d x z) :
    LocalAnchor Q e f p x z := by
  obtain ⟨fx,a,b,c,u,ea,xa,fb,ab,ce,bc,eu,uc,zu⟩ := h
  have incl : ∀ t, Contact.A Q p t → Contact.A Q d t := fun _ pt =>
    frame_direction.mpr (total_aligned_flip
      (am_along (total_aligned_flip (frame_direction.mp pt)) (am_rev dp)))
  exact ⟨fx,a,b,c,u,ea,xa,fb,fun t pt => ab t (incl t pt),ce,bc,eu,
    fun t pt => uc t (incl t pt),zu⟩

/-- Gluing is forced. Compare the two diagrams successively at
    the first axis, second axis, crossing, first axis and output. -/
theorem local_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (de : Q d e) (df : Q d f) (l : LocalAnchor Q e f d x y)
    (r : LocalAnchor Q e f d x z) : SameRow Q y z := by
  obtain ⟨xy,a,b,c,u,ea,xa,fb,ab,ce,bc,eu,uc,yu⟩ := l
  obtain ⟨xz,i,j,k,v,ei,xi,fj,ij,ke,jk,ev,vk,zv⟩ := r
  have ai := early_conj_line sym loop run loop (frame_direction.mp ea) (frame_direction.mp ei)
    ((frame_directional sym).mp (fun t et => (xa t et).symm.trans (xi t et)))
  have bj := local_other_line sym loop rot fe run df fb fj
    (fun t dt => (ab t dt).symm.trans ((ai t).trans (ij t dt)))
  have ck := both c k ((frame_directional sym).mpr (rb_shift_meet sym ce ke))
    (fun t ft => (bc t ft).symm.trans ((bj t).trans (jk t ft)))
  have uv := early_conj_line sym loop run (sym _ _ de) (frame_direction.mp eu) (frame_direction.mp ev)
    ((frame_directional sym).mp (fun t dt => (uc t dt).trans ((ck t).trans (vk t dt).symm)))
  exact both y z (fun t et => (yu t et).trans ((uv t).trans (zv t et).symm))
    (fun t ft => (xy t ft).symm.trans (xz t ft))

/-- Each common contact itself completes the transverse mark's
    diagram. The two initial projections are blank. -/
theorem local_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (de : Q d e) (df : Q d f) : LocalAnchor Q e f d f d := by
  have ff := (rot.1.edge fe fe).mpr loop
  exact ⟨(frame_directional sym).mpr (rb_shift_meet sym ff df),o,o,e,e,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),
    fun t et => ⟨fun h => (hs_perp_line rot fe (frame_direction.mp et) h).elim,
      fun h => (zero t h).elim⟩,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,loop,
    fun t ft => ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 f e fe t (total_aligned_flip (frame_direction.mp ft)) (sym _ _ h)).elim⟩,
    .inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,
    (frame_directional sym).mpr (rb_shift_meet sym de loop)⟩

end

/-! ## RHLocalCompare -/
section
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop}
variable {e o f d k n p q t u x y z : X}
variable {h : X}
variable {A B R : X → X → Prop}

/-- The diagram at the blank has the unit as an output without
    requiring a specified common contact or any separation test. -/
theorem local_origin (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) : LocalAnchor Q e f d o e := by
  have oe : Contact.Agree Q f o e := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 f e fe t (total_aligned_flip (frame_direction.mp ft)) (sym _ _ h)).elim⟩
  exact ⟨oe,o,o,e,e,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ => Iff.rfl,loop,oe,
    .inl (fun _ => Iff.rfl),fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- A live direction missing the first axis is a rescaling of f.
    Its preimage and the preimage of f both lie on the first axis.
    Move between them there and transport the move back. -/
theorem local_transverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (live : ¬ Origin Q k) (silent : Same Q e k o) :
    ∃ A B, sc_pair Q A B ∧ A f k := by
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨u,uk⟩ := rot.1.right k
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  have fu := rr_quiet rot.1.flip fe uk (fun t et kt => zero t ((silent t et).mp kt))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => fu t ft ut)
  obtain ⟨_,_,q,qn⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨_,_,p,pu⟩ := (contact_reach sym loop run eu).resolve_left
    (fun z => live ((rot.1.origin uk).mp z))
  exact ⟨_,_,ir_pair rot.1 (sc_join (rb_shift_back q) p),n,u,nf,uk,e,qn,pu⟩

end

/-! ## RHReadingDecide -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e x y : X}

/-- A representative decides whether this row has any contact
    on the marked direction. The paired change supplies a witness. -/
theorem reading_available (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (read : ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a) :
    (∃ t, Contact.A Q e t ∧ Q x t) ∨ ¬ ∃ t, Contact.A Q e t ∧ Q x t := by
  obtain ⟨a,ea,xa⟩ := read
  rcases contact_reach sym loop run (frame_direction.mp ea) with zero|⟨_,_,p,h⟩
  · exact .inr (fun ⟨t,et,xt⟩ => zero t ((xa t et).mp xt))
  obtain ⟨t,ht⟩ := p.2.1.1 e
  have et := frame_direction.mpr ((p.2.1.2.2 ht e).mp am_unit)
  exact .inl ⟨t,et,(xa t et).mpr ((p.2.2 h ht).mp loop)⟩

end

/-! ## RHReadingMatch -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b i j l m p q r t u v x y z : X}
variable {h : X}
variable {H G A : X → X → Prop}

theorem raw_self : Contact.Match Q x y x y :=
  fun _ _ p _ _ xi xj => sc_row (repeat_paired.mp p) xi xj y

theorem raw_flip (h : Contact.Match Q x y u v) : Contact.Match Q u v x y :=
  fun _ _ p _ _ ui xj => (h _ _ p _ _ xj ui).symm

theorem raw_chain (l : Contact.Match Q x y u v) (r : Contact.Match Q u v a b) :
    Contact.Match Q x y a b := by
  intro H G p i j xi aj
  obtain ⟨t,ut⟩ := p.1.1 u
  exact (l H G p i t xi ut).trans (r H G p t j ut aj)

/-- A matching reference name carries its own evidence of detection
    once the direction reproduces. -/
theorem raw_of_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a)
    (m : Contact.Match Q x y e a) : RawRead Q e x y a := by
  refine ⟨ea,m,?_⟩
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨H,G,p,ha⟩
  · exact .inl z
  obtain ⟨t,et⟩ := p.2.1.1 e
  obtain ⟨i,xi⟩ := p.2.1.1 x
  have pair := repeat_paired.mpr (sc_swap sym p)
  exact .inr ⟨G,H,i,pair,xi,(m G H pair i t xi et).mpr (sym _ _ ((p.2.2 ha et).mp loop))⟩

/-- Reference cells test all names in their own direction. -/
theorem raw_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (m : Contact.Match Q e x e y) :
    Contact.Agree Q e x y := by
  intro t et
  rcases contact_reach sym loop run (frame_direction.mp et) with z|⟨_,_,p,h⟩
  · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
  have w := m _ _ (repeat_paired.mpr p) t t h h
  exact ⟨fun q => sym _ _ (w.mp (sym _ _ q)),fun q => sym _ _ (w.mpr (sym _ _ q))⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
