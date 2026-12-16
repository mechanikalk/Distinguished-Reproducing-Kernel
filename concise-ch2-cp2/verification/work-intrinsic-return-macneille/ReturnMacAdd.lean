import ReturnMacBase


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}


/-- An actual sum belongs to the cut it generates. -/
theorem mc_sum_intro (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (ux : U x) (vy : V y) (xy : Plus Q e f x y z) : mc_sum Q e f U V z :=
  ⟨(mc_fixed u ux).add s.1.spine (mc_fixed v vy) xy xy,
    fun _ high => high.2 z ⟨x,y,ux,vy,xy⟩⟩

/-- Add any upper bounds of the two inputs to bound the raw sums. -/
theorem mc_sum_state (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V) :
    mc_state Q e f (mc_sum Q e f U V) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  apply mc_close s
  · rintro _ ⟨_,_,ux,vy,xy⟩
    exact (mc_fixed u ux).add p (mc_fixed v vy) xy xy
  · obtain ⟨a,ua⟩ := u.1
    obtain ⟨b,vb⟩ := v.1
    obtain ⟨c,ab⟩ := g.sum_exists p.origin (mc_fixed u ua).1 (mc_fixed v vb).1
    exact ⟨c,a,b,ua,vb,ab⟩
  obtain ⟨a,ua⟩ := u.2.1
  obtain ⟨b,vb⟩ := v.2.1
  obtain ⟨c,ab⟩ := g.sum_exists p.origin ua.1.1 vb.1.1
  refine ⟨c,ua.1.add p vb.1 ab ab,?_⟩
  rintro _ ⟨x,y,ux,vy,xy⟩
  exact positive_below_add p s.from_contact (ua.2 x ux) (vb.2 y vy) xy ab

theorem mc_sum_comm (s : Start Q e f o) :
    mc_sum Q e f U V x ↔ mc_sum Q e f V U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨fx,below⟩
    exact ⟨fx,fun b top => below b ⟨top.1,fun w ⟨a,c,ua,vc,ac⟩ =>
      top.2 w ⟨c,a,vc,ua,g.commute p.origin ac⟩⟩⟩
  rintro ⟨fx,below⟩
  exact ⟨fx,fun b top => below b ⟨top.1,fun w ⟨a,c,va,uc,ac⟩ =>
    top.2 w ⟨c,a,uc,va,g.commute p.origin ac⟩⟩⟩

/-- Subtract the fixed summand y from the proposed bound b. The
    residual bounds U exactly when it bounds the entire hull of U. -/
theorem mc_add_residual (s : Start Q e f o) (fixed : ∀ x, U x → Adjoint Q e f x x)
    (fy : Adjoint Q e f y y) (fb : Adjoint Q e f b b) :
    (∀ x z, mc_hull Q e f U x → Plus Q e f x y z → NormBelow Q e f z b) ↔
    (∀ x z, U x → Plus Q e f x y z → NormBelow Q e f z b) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  constructor
  · intro all x z ux xy
    exact all x z ⟨fixed x ux,fun _ top => top.2 x ux⟩ xy
  intro all x z hx xy
  obtain ⟨r,yr⟩ := g.solve p.origin fy.1 fb.1
  apply (norm_add_iff p (g.commute p.origin xy) yr).mpr
  refine hx.2 r ⟨norm_fixed_gap p fy fb yr,?_⟩
  intro a ua
  obtain ⟨t,ay⟩ := g.sum_exists p.origin (fixed a ua).1 fy.1
  exact (norm_add_iff p (g.commute p.origin ay) yr).mp (all a t ua ay)

theorem mc_sum_translate (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (fy : Adjoint Q e f y y) (fb : Adjoint Q e f b b) :
    (∀ c d, mc_sum Q e f U V c → Plus Q e f c y d → NormBelow Q e f d b) ↔
    (∀ x z c d, U x → V z → Plus Q e f x z c → Plus Q e f c y d → NormBelow Q e f d b) := by
  constructor
  · exact fun all _ _ c d ux vz xz cy => all c d (mc_sum_intro s u v ux vz xz) cy
  intro all
  have fixed : ∀ c, (∃ x z, U x ∧ V z ∧ Plus Q e f x z c) → Adjoint Q e f c c :=
    fun _ ⟨_,_,ux,vz,xz⟩ => (mc_fixed u ux).add s.1.spine (mc_fixed v vz) xz xz
  apply (mc_add_residual s fixed fy fb).mpr
  rintro c d ⟨x,z,ux,vz,xz⟩ cy
  exact all x z c d ux vz xz cy

/-- Both groupings have precisely the upper bounds of the raw triple
    sums. Reassociation only uses translations of the fixed line. -/
theorem mc_sum_assoc (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (w : mc_state Q e f W) :
    mc_sum Q e f (mc_sum Q e f U V) W x ↔ mc_sum Q e f U (mc_sum Q e f V W) x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨fx,below⟩
    refine ⟨fx,fun t high => below t ⟨high.1,?_⟩⟩
    rintro d ⟨c,y,hc,wy,cy⟩
    refine (mc_sum_translate s u v (mc_fixed w wy) high.1).mpr ?_ c d hc cy
    intro a b l m ua vb ab ly
    obtain ⟨k,by'⟩ := g.sum_exists p.origin (mc_fixed v vb).1 (mc_fixed w wy).1
    exact high.2 m ⟨a,k,ua,mc_sum_intro s v w vb wy by',add_chain p ab by' ly⟩
  rintro ⟨fx,below⟩
  refine ⟨fx,fun t high => below t ⟨high.1,?_⟩⟩
  rintro d ⟨y,c,uy,hc,yc⟩
  refine (mc_sum_translate s v w (mc_fixed u uy) high.1).mpr ?_ c d hc (g.commute p.origin yc)
  intro a b l m va wb ab ly
  obtain ⟨k,ya⟩ := g.sum_exists p.origin (mc_fixed u uy).1 (mc_fixed v va).1
  obtain ⟨j,kb⟩ := g.sum_exists p.origin ya.1 (mc_fixed w wb).1
  have jm := p.plus_assoc ya ab kb (g.commute p.origin ly)
  exact high.2 m ⟨k,b,mc_sum_intro s u v uy va ya,wb,jm ▸ kb⟩

/-- The sum of principal cuts is the principal cut of the exact sum. -/
theorem mc_sum_point (s : Start Q e f o) (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y)
    (xy : Plus Q e f x y z) :
    mc_sum Q e f (mc_point Q e f x) (mc_point Q e f y) t ↔ mc_point Q e f z t := by
  have p := s.1.spine
  constructor
  · intro m
    refine m.2 z ⟨ax.add p ay xy xy,?_⟩
    rintro _ ⟨_,_,hx,hy,add⟩
    exact positive_below_add p s.from_contact hx hy add xy
  intro tz
  have u := mc_principal s ax
  have v := mc_principal s ay
  exact mc_down s (mc_sum_state s u v)
    (mc_sum_intro s u v (norm_refl p ax.1) (norm_refl p ay.1) xy) tz

theorem mc_sum_zero (s : Start Q e f o) (u : mc_state Q e f U) :
    mc_sum Q e f U (mc_point Q e f o) x ↔ U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨fx,below⟩
    refine (u.2.2 x).mpr ⟨fx,fun b high => below b ⟨high.1,?_⟩⟩
    rintro _ ⟨a,_,ua,co,ac⟩
    exact positive_below_add p s.from_contact (high.2 a ua) co ac
      (g.plus_zero high.1.1 p.origin)
  intro ux
  exact mc_sum_intro s u (mc_principal s (adjoint_zero p)) ux
    (norm_refl p (zero_axis p.origin)) (g.plus_zero (mc_fixed u ux).1 p.origin)

theorem mc_sum_zero_left (s : Start Q e f o) (u : mc_state Q e f U) :
    mc_sum Q e f (mc_point Q e f o) U x ↔ U x :=
  (mc_sum_comm s).trans (mc_sum_zero s u)

/-- Closing both inputs preserves every upper comparison of raw sums. -/
theorem mc_sum_raw_upper (s : Start Q e f o) (fu : ∀ x, U x → Adjoint Q e f x x)
    (fv : ∀ y, V y → Adjoint Q e f y y) :
    lub_upper Q e f (fun z => ∃ x y,
      mc_hull Q e f U x ∧ mc_hull Q e f V y ∧ Plus Q e f x y z) b ↔
    lub_upper Q e f (fun z => ∃ x y, U x ∧ V y ∧ Plus Q e f x y z) b := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨fb,upper⟩
    exact ⟨fb,fun z ⟨x,y,ux,vy,xy⟩ =>
      upper z ⟨x,y,mc_in (fu x ux) ux,mc_in (fv y vy) vy,xy⟩⟩
  rintro ⟨fb,upper⟩
  refine ⟨fb,?_⟩
  rintro z ⟨x,y,hx,hy,xy⟩
  refine (mc_add_residual s fu hy.1 fb).mpr ?_ x z hx xy
  intro a d ua ay
  refine (mc_add_residual s fv (fu a ua) fb).mpr ?_ y d hy (g.commute p.origin ay)
  exact fun c t vc ca => upper t ⟨a,c,ua,vc,g.commute p.origin ca⟩

theorem mc_sum_point_iff (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (ay : Adjoint Q e f y y) (az : Adjoint Q e f z z) :
    Plus Q e f x y z ↔
      ∀ t, mc_sum Q e f (mc_point Q e f x) (mc_point Q e f y) t ↔ mc_point Q e f z t := by
  constructor
  · exact fun xy _ => mc_sum_point s ax ay xy
  intro represent
  have p := s.1.spine
  obtain ⟨c,xy⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ax.1 ay.1
  have same (t : X) : mc_point Q e f c t ↔ mc_point Q e f z t :=
    (mc_sum_point s ax ay xy).symm.trans (represent t)
  have eq := norm_antisymm p ((same c).mp (norm_refl p xy.1)) ((same z).mpr (norm_refl p az.1))
  exact eq ▸ xy

#print axioms mc_sum_intro
#print axioms mc_sum_state
#print axioms mc_sum_comm
#print axioms mc_add_residual
#print axioms mc_sum_translate
#print axioms mc_sum_assoc
#print axioms mc_sum_point
#print axioms mc_sum_zero
#print axioms mc_sum_zero_left
#print axioms mc_sum_raw_upper
#print axioms mc_sum_point_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
