import TrackInput
import ReturnHalfThermal
import ReturnResidualAdjoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Counting names and the former geometric marks use the same successor
    and zero relation when the contact frame has an actual axis. -/
theorem trm_mark (w : rw_marked Q e o f M D P) (p : Spine Q e g o) :
    rc_count Q e o x ↔ Projective.Mark Q e x := by
  constructor
  · intro hx
    apply rc_induct hx (Projective.Mark Q e)
    · exact fun _ r => Projective.Mark.zero ((am_is_zero w).mpr r)
    intro a b ha ma s
    exact ma.step ⟨ma.radial,.inl rfl,(p.aligned_axis b).mp (rc_axis w (rc_succ ha s)),s⟩
  exact fun h => h (rc_count Q e o) (fun _ z => rc_null ((am_is_zero w).mp z))
    (fun _ _ a s => rc_succ a s.2.2.2)

theorem trm_adjoint (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e)
    (h : am_star Q e o a b) : Adjoint Q e g a b := by
  rcases h with ⟨r,t⟩|⟨H,J,m,ea,be⟩
  · obtain rfl := p.pin ((am_is_zero w).mpr r)
    obtain rfl := p.pin ((am_is_zero w).mpr t)
    exact adjoint_zero p
  exact rs_adjoint p anc (am_exact w m) ea be

theorem trm_star (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e)
    (ra : Radial Q e a) (h : Adjoint Q e g a b) : am_star Q e o a b := by
  obtain ⟨x,_,s,_⟩ := am_star_total w (rw_align ra)
  exact adjoint_unique p (trm_adjoint w p anc s) h ▸ s

/-- The cone of represented norms is precisely the cone of squares
    of fixed scalar rows. -/
theorem trm_cone (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e) :
    SquareValue Q e g a ↔ ro_real_square Q e o a := by
  constructor
  · rintro ⟨x,y,ad,xy⟩
    exact rr_norm w (trm_star w p anc (product_axes xy).1 ad)
      ((tx_product w p ad.1).mpr xy)
  rintro ⟨x,s,xx⟩
  have ad := trm_adjoint w p anc s
  exact ⟨x,x,ad,(tx_product w p ad.1).mp xx⟩

theorem trm_order_mark (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e)
    (rx : Radial Q e x) (ry : Radial Q e y) :
    NormBelow Q e g x y ↔ SameRow Q x y ∨ ro_less Q e o x y := by
  constructor
  · rintro ⟨z,h,xz⟩
    rcases ro_cases w z with zero|live
    · have eq := (norm_equal p xz).mpr ((am_is_zero w).mpr zero)
      exact .inl (eq ▸ am_refl)
    exact .inr ⟨z,⟨(trm_cone w p anc).mp h,live⟩,
      ((p.incidence.projective_plus p.moves _ _ _).mpr xz).2.2.2⟩
  rintro (r|⟨z,h,xz⟩)
  · have xo := ((an_group w).reversible.zero (ra_origin w) x).2
    exact ⟨o,(trm_cone w p anc).mpr ro_zero,
      (p.incidence.projective_plus p.moves _ _ _).mp
        ⟨rx,zero_axis p.origin,ry,(ag_rows w am_refl am_refl r).mp xo⟩⟩
  exact ⟨z,(trm_cone w p anc).mpr h.1,
    (p.incidence.projective_plus p.moves _ _ _).mp
      ⟨rx,(p.aligned_axis z).mp (cq_axis w h),ry,xz⟩⟩

/-- A non-strict bound on all fixed values gives a strict bound for each
    positive value by taking the next mark. The converse uses the zero mark
    for all nonpositive fixed values. -/
theorem trm_bound (w : rw_marked Q e o f M D P) (p : Spine Q e g o) (anc : Anchor Q e) :
    hr_bounded Q e g ↔ tr_marks Q e o := by
  constructor
  · intro bound x px
    have ad := trm_adjoint w p anc (ro_self w px.1)
    obtain ⟨i,mi,xi⟩ := bound x ad
    obtain ⟨j,hj,ij,_⟩ := rc_successor w ((trm_mark w p).mpr mi)
    have lt := roc_next w ij
    refine ⟨j,hj,?_⟩
    rcases (trm_order_mark w p anc ad.1 mi.radial).mp xi with r|l
    · exact ro_lt_rows w lt (am_rev r) am_refl
    exact ro_trans w l lt
  intro bound x ax
  have sx := trm_star w p anc ax.1 ax
  rcases ro_total w sx am_star_zero with r|lt|gt
  · exact ⟨o,Projective.Mark.zero p.origin,
      (trm_order_mark w p anc ax.1 (zero_axis p.origin)).mpr (.inl r)⟩
  · exact ⟨o,Projective.Mark.zero p.origin,
      (trm_order_mark w p anc ax.1 (zero_axis p.origin)).mpr (.inr lt)⟩
  obtain ⟨i,hi,xi⟩ := bound x ((ro_pos_iff w).mpr gt)
  have mi := (trm_mark w p).mp hi
  exact ⟨i,mi,(trm_order_mark w p anc ax.1 mi.radial).mpr (.inr xi)⟩

/-- A returning frame suffices to compare the range criterion with
    the mark bound. The test for nonpositive fixed values uses zero. -/
theorem trm_range (w : rw_marked (Links K) e o f M D P)
    (r : ReturnsAt K e g o) : Range.Unique K ↔ tr_marks (Links K) e o := by
  have p := r.spine
  have anc := (geometry r).2.1
  apply Iff.trans (Range.unique_bound r)
  apply Iff.trans _ (trm_bound w p anc)
  constructor
  · intro bound x ax
    have sx := trm_star w p anc ax.1 ax
    rcases ro_total w sx am_star_zero with z|lt|gt
    · exact ⟨o,Projective.Mark.zero p.origin,
        (trm_order_mark w p anc ax.1 (zero_axis p.origin)).mpr (.inl z)⟩
    · exact ⟨o,Projective.Mark.zero p.origin,
        (trm_order_mark w p anc ax.1 (zero_axis p.origin)).mpr (.inr lt)⟩
    exact bound x ((trm_cone w p anc).mpr ((ro_pos_iff w).mpr gt).1)
  exact fun bound x sx => bound x (trm_adjoint w p anc (ro_self w ((trm_cone w p anc).mp sx)))

theorem trm_decay (w : rw_marked (Links K) e o f M D P)
    (r : ReturnsAt K e g o) {a b : Nat} (pos : 1 ≤ b) :
    rg_decays K e g a b ↔ tr_marks (Links K) e o ∧ b < a :=
  (rg_sharp r pos).trans (and_congr (trm_range w r) Iff.rfl)

theorem trm_decay_iff (w : rw_marked (Links K) e o f M D P)
    (r : ReturnsAt K e g o) :
    rg_decays K e g 3 2 ↔ tr_marks (Links K) e o :=
  (trm_decay w r (a:=3) (b:=2) (Nat.le.step (Nat.le.refl))).trans
    ⟨And.left,fun marks => ⟨marks,Nat.le.refl⟩⟩

#print axioms trm_range
#print axioms trm_decay
#print axioms trm_decay_iff
#print axioms trm_mark
#print axioms trm_adjoint
#print axioms trm_star
#print axioms trm_cone
#print axioms trm_order_mark
#print axioms trm_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
