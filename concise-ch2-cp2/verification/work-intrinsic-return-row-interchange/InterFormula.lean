import InterVertical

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

theorem dc_ap_sep (w : dc_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (s : Same Q e a b) : SameRow Q a b := by
  have qa := (dc_rs_line w (dc_ra_origin w) _).mpr ra
  have qb := (dc_rs_line w (dc_ra_origin w) _).mpr rb
  exact dc_av_separate w s (fun t r => ⟨fun h => (qa t r h).elim,fun h => (qb t r h).elim⟩)

theorem dc_ap_unique (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (k : ap_value Q e o x y b) : SameRow Q a b := by
  apply dc_ap_sep w h.1 k.1
  intro t rt
  obtain ⟨_,p,_⟩ := dc_am_total w (rw_align rt) y
  exact (h.2 p).symm.trans (k.2 p)

theorem dc_ap_compat (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (xu : SameRow Q x u) (yv : SameRow Q y v) (ab : SameRow Q a b) :
    ap_value Q e o u v b := by
  refine ⟨am_along h.1 ab,?_⟩
  intro t s ts
  exact (xu s).symm.trans ((h.2 (dc_am_move w ts am_refl (am_rev yv) am_refl)).trans (ab t))

theorem dc_ap_zero (w : dc_marked Q e o f M D P) (x : X) : ap_value Q e o o x o :=
  ⟨dc_am_null w,fun {_ _} _ => ⟨fun h => (dc_ra_origin w _ h).elim,fun h => (dc_ra_origin w _ h).elim⟩⟩

theorem dc_ap_null (w : dc_marked Q e o f M D P) (oy : Origin Q y) (x : X) :
    ap_value Q e o x y o := by
  refine ⟨dc_am_null w,?_⟩
  intro t u m
  have z := (dc_am_is_zero w).mpr ((dc_am_zero w m).mpr (.inr ((dc_am_is_zero w).mp oy)))
  exact ⟨fun h => (z x (w.1 _ _ h)).elim,fun h => (dc_ra_origin w _ h).elim⟩

theorem dc_ap_equal (w : dc_marked Q e o f M D P) (ny : ¬ Origin Q y)
    (h : ap_value Q e o x y a) (k : ap_value Q e o z y a) : Same Q y x z := by
  intro t rt
  rcases dc_ag_classify w t with zo|⟨u,tu⟩
  · exact ⟨fun v => (zo _ (w.1 _ _ v)).elim,fun v => (zo _ (w.1 _ _ v)).elim⟩
  obtain ⟨H,J,p,yt⟩ := dc_af_orbit w ny (fun o => o _ tu) (rw_align rt)
  obtain ⟨b,eb⟩ := p.1.1 e
  have m : am_mul Q e o b y t := am_of p eb yt
  exact (h.2 m).trans (k.2 m).symm

theorem dc_ap_change (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (s : Same Q y z x) : ap_value Q e o z y a := by
  refine ⟨h.1,?_⟩
  intro t u m
  have ru : Aligned Q y u := by
    rcases m with ⟨_,uo⟩|⟨_,_,p,_,yu⟩
    · exact am_along (rw_align (zero_axis (dc_ra_origin w))) (am_rev uo)
    exact p.1.aligned yu
  exact (dc_av_test w s ru).trans (h.2 m)

theorem dc_ap_linear (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (bx : am_mul Q e o b x z) (ba : am_mul Q e o b a c) : ap_value Q e o z y c := by
  refine ⟨dc_am_closed w ba h.1,?_⟩
  intro t u ty
  obtain ⟨d,rd,bd,_⟩ := dc_am_star_total w (dc_ad_axis w ba)
  obtain ⟨r,du,_⟩ := dc_am_total w rd u
  obtain ⟨s,dt,_⟩ := dc_am_total w rd t
  exact (dc_am_adjoint w bd bx du).trans
    ((h.2 (dc_am_compose w dt ty du)).trans (dc_am_adjoint w bd ba dt).symm)

theorem dc_ap_divide (w : dc_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (na : ¬ SameRow Q a o) : ∃ t, am_mul Q e o t a b := by
  obtain ⟨i,_,_,_,_,ia,_⟩ := dc_am_inverse w ra na
  obtain ⟨t,bi,_⟩ := dc_am_total w rb i
  exact ⟨t,dc_am_compose w bi ia (dc_am_one_right w rb)⟩

theorem dc_ap_add (w : dc_marked Q e o f M D P) (h : ap_value Q e o x t a)
    (k : ap_value Q e o y t b) (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) :
    ap_value Q e o z t c := by
  have g := dc_an_group w
  have zero := g.reversible.zero g.origin
  rcases dc_ag_classify w t with ot|⟨r,tr⟩
  · have ao := dc_ap_unique w h (dc_ap_null w ot x)
    have bo := dc_ap_unique w k (dc_ap_null w ot y)
    have oc := g.single (zero o).1 ((dc_ag_rows w ao bo am_refl).mp ab)
    exact dc_ap_compat w (dc_ap_null w ot z) am_refl am_refl oc
  have nt : ¬ Origin Q t := fun q => q _ tr
  have same {u v} (p : IntrinsicSum Q x u v) (tu : Same Q t y u) : Same Q t z v :=
    g.reversible.compatible nt (fun _ _ => Iff.rfl) tu xy p
  rcases dc_ag_classify w a with oa|⟨r,ar⟩
  · have ao := (dc_am_is_zero w).mp oa
    have xo := dc_ap_equal w nt (dc_ap_compat w h am_refl am_refl ao) (dc_ap_zero w t)
    have zy := g.reversible.compatible nt xo (fun _ _ => Iff.rfl) xy (zero y).1
    have bc := g.single (zero b).1 ((dc_ag_rows w ao am_refl am_refl).mp ab)
    exact dc_ap_compat w (dc_ap_change w k zy) am_refl am_refl bc
  obtain ⟨i,ia⟩ := dc_ap_divide w h.1 k.1 (fun ao => (dc_am_is_zero w).mpr ao _ ar)
  have ri := dc_ad_axis w ia
  obtain ⟨u,ix,_⟩ := dc_am_total w ri x
  have yu := dc_ap_equal w nt k (dc_ap_linear w h ix ia)
  obtain ⟨j,ej⟩ := g.reversible.total e i
  have rj := dc_an_sum_axis w am_unit ri ej
  obtain ⟨v,jx,_⟩ := dc_am_total w rj x
  obtain ⟨d,ja,_⟩ := dc_am_total w rj a
  have xv := dc_ad_right w g ej am_one_left ix jx
  have ad := dc_ad_right w g ej am_one_left ia ja
  exact dc_ap_compat w (dc_ap_change w (dc_ap_linear w h jx ja) (same xv yu))
    am_refl am_refl (g.single ad ab)

theorem dc_ap_swap (w : dc_marked Q e o f M D P)
    (h : ap_value Q e o x y a) (s : am_star Q e o a b) : ap_value Q e o y x b := by
  have rb := dc_am_star_axis w (dc_am_star_rev w s)
  refine ⟨rb,?_⟩
  intro t u tx
  obtain ⟨i,ri,ti,_⟩ := dc_am_star_total w (dc_ad_axis w tx)
  obtain ⟨v,iy,_⟩ := dc_am_total w ri y
  obtain ⟨k,at',_⟩ := dc_am_total w h.1 t
  have eq : Q k e ↔ Q a i := dc_ar_right w ti at' (am_one_left (e := e))
  exact (dc_ar_sym w).trans ((dc_am_adjoint w ti tx iy).trans
    ((h.2 iy).trans (eq.symm.trans (((dc_am_character w h.1).mp s t k at').trans (dc_ar_sym w)))))

theorem dc_ap_coordinates (w : dc_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a) :
    ap_value Q e o z e a ∧ ap_value Q e o z f b := by
  refine ⟨⟨ra,?_⟩,⟨dc_ad_axis w bf,fun m => dc_av_second w s bf ra m⟩⟩
  intro t u te
  have rt := dc_ad_axis w te
  have ut := dc_am_congr w te (dc_am_one_right w rt) am_refl am_refl
  exact (rw_column w.1 ut).trans (dc_av_project w s bf ra rt)

theorem dc_ap_formula (w : dc_marked Q e o f M D P)
    (g : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x)
    (h : IntrinsicSum Q c y t) (df : am_mul Q e o d f y)
    (ci : am_star Q e o c i) (dj : am_star Q e o d j)
    (ai : am_mul Q e o a i u) (bj : am_mul Q e o b j v)
    (uv : IntrinsicSum Q u v k) : ap_value Q e o z t k := by
  have co := dc_ap_coordinates w h df (dc_am_star_axis w ci)
  exact dc_ap_add w
    (dc_ap_linear w (dc_ap_swap w co.1 ci) (dc_am_one_right w (dc_ad_axis w ai)) ai)
    (dc_ap_linear w (dc_ap_swap w co.2 dj) bf bj) g uv

#print axioms dc_ap_sep
#print axioms dc_ap_unique
#print axioms dc_ap_compat
#print axioms dc_ap_zero
#print axioms dc_ap_null
#print axioms dc_ap_equal
#print axioms dc_ap_change
#print axioms dc_ap_linear
#print axioms dc_ap_divide
#print axioms dc_ap_add
#print axioms dc_ap_swap
#print axioms dc_ap_coordinates
#print axioms dc_ap_formula
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
