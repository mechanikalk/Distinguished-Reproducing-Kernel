import ReturnLimitBase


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {S : Nat → X → Prop} {i₀ j₀ : Nat}

/-- Running maximum of a sequence, described by membership in the
    prefix and domination of all members of that prefix. -/
def lim_peak (Q : X → X → Prop) (e f : X) (S : Nat → X → Prop) (n : Nat) (x : X) :=
  (∃ i, i ≤ n ∧ S i x) ∧ ∀ j y, j ≤ n → S j y → NormBelow Q e f y x

theorem lim_peak_monotone (le : i₀ ≤ j₀)
    (p : lim_peak Q e f S i₀ x) (q : lim_peak Q e f S j₀ y) : NormBelow Q e f x y := by
  obtain ⟨i,hi,ix⟩ := p.1
  exact q.2 i x (Nat.le_trans hi le) ix

theorem lim_peak_fixed (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (p : lim_peak Q e f S i₀ x) : Adjoint Q e f x x := by
  obtain ⟨i,_,ix⟩ := p.1
  exact fixed i x ix

theorem lim_peak_exists (h : rf_law Q e o) (s : Start Q e f o)
    (seq : lim_sequence S) (fixed : ∀ n z, S n z → Adjoint Q e f z z) (n : Nat) :
    ∃ x, lim_peak Q e f S n x := by
  have p := s.1.spine
  induction n with
  | zero =>
    obtain ⟨x,hx,only⟩ := seq 0
    refine ⟨x,⟨0,Nat.le_refl _,hx⟩,?_⟩
    intro i y hi hy
    obtain rfl := Nat.eq_zero_of_le_zero hi
    obtain rfl := only _ hy
    exact norm_refl p (fixed _ _ hx).1
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,only⟩ := seq (n+1)
    have fy := fixed _ _ hy
    rcases lub_total h s (lim_peak_fixed fixed hx) fy with xy|yx
    · refine ⟨y,⟨n+1,Nat.le_refl _,hy⟩,?_⟩
      intro i z hi hz
      rcases Nat.lt_or_eq_of_le hi with lt|rfl
      · exact norm_trans p s.from_contact (hx.2 _ _ (Nat.le_of_lt_succ lt) hz) xy
      obtain rfl := only _ hz
      exact norm_refl p fy.1
    obtain ⟨i,le,ix⟩ := hx.1
    refine ⟨x,⟨i,Nat.le.step le,ix⟩,?_⟩
    intro j z hj hz
    rcases Nat.lt_or_eq_of_le hj with lt|rfl
    · exact hx.2 _ _ (Nat.le_of_lt_succ lt) hz
    exact (only _ hz).symm ▸ yx

/-- Normalize the running maxima into the compact radial interval.
    The origin represents the first value and the unit represents one
    above an upper bound. Restore the least upper bound on the line. -/
theorem lim_recover (h : rf_law Q e o) (s : Start Q e f o) (r : lim_rise Q e f o)
    (S : Nat → X → Prop) (seq : lim_sequence S)
    (fixed : ∀ n z, S n z → Adjoint Q e f z z)
    (bound : ∃ b, lub_upper Q e f (fun z => ∃ n, S n z) b) :
    ∃ a, lub_upper Q e f (fun z => ∃ n, S n z) a ∧
      ∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b := by
  have p := s.1.spine
  obtain ⟨a,ha,_⟩ := seq 0
  have fa := fixed _ _ ha
  obtain ⟨b,fb,upper⟩ := bound
  obtain ⟨d,z,sd,nd,bz,ao,ze⟩ := lub_int_window s fa fb (upper a ⟨0,ha⟩)
  let M := fun n y => Adjoint Q e f y y ∧ ∃ x, lim_peak Q e f S n x ∧ lub_int_coord Q e f a d x y
  have total (n) : ∃ y, M n y := by
    obtain ⟨x,mx⟩ := lim_peak_exists h s seq fixed n
    obtain ⟨y,fy,xy⟩ := lub_int_normalize s fa sd nd (lim_peak_fixed fixed mx)
    exact ⟨y,fy,x,mx,xy⟩
  have mono {i j u v} (le : i ≤ j) (iu : M i u) (jv : M j v) : NormBelow Q e f u v := by
    obtain ⟨_,_,mx,xu⟩ := iu
    obtain ⟨_,_,my,yv⟩ := jv
    exact (lub_int_compare s sd nd xu yv).mp (lim_peak_monotone le mx my)
  have runs : lim_sequence M := by
    intro i
    obtain ⟨y,my⟩ := total i
    exact ⟨y,my,fun _ mv => norm_antisymm p (mono (Nat.le_refl _) mv my)
      (mono (Nat.le_refl _) my mv)⟩
  have read : ∀ n y, M n y → ∃ w, Projective.quadrance Q e true o w y := by
    rintro n y ⟨fy,x,mx,xy⟩
    obtain ⟨i,_,ix⟩ := mx.1
    exact (lub_radial s).mpr ⟨fy,lub_int_bounds s sd nd bz ao ze xy
      (mx.2 _ _ (Nat.zero_le n) ha) (upper x ⟨i,ix⟩)⟩
  obtain ⟨v,hv,least⟩ := r M runs read (fun n _ _ => mono (Nat.le_succ n))
  obtain ⟨w,fw,wv⟩ := lub_int_restore s fa sd hv.1
  refine ⟨w,⟨fw,?_⟩,?_⟩
  · rintro x ⟨n,nx⟩
    obtain ⟨y,fy,u,mu,uy⟩ := total n
    have uv := (lub_int_compare s sd nd uy wv).mpr (hv.2 y ⟨n,fy,u,mu,uy⟩)
    exact norm_trans p s.from_contact (mu.2 n x (Nat.le_refl n) nx) uv
  rintro t ⟨ft,ut⟩
  obtain ⟨l,fl,tl⟩ := lub_int_normalize s fa sd nd ft
  apply (lub_int_compare s sd nd wv tl).mpr
  apply least l
  refine ⟨fl,?_⟩
  rintro y ⟨_,_,x,mx,xy⟩
  obtain ⟨i,_,ix⟩ := mx.1
  exact (lub_int_compare s sd nd xy tl).mp (ut x ⟨i,ix⟩)

/-- A decided predicate on the generated line has a sequential
    presentation whenever it is inhabited. Replace excluded entries
    by one witnessed member, allowing repetitions. -/
theorem lim_filter_listing {D : Nat → X → Prop} (d : lim_listing Q e f o D)
    (inside : ∀ x, U x → cb_constructible Q e f o x)
    (test : ∀ x, cb_constructible Q e f o x → U x ∨ ¬ U x) (pop : ∃ x, U x) :
    ∃ S : Nat → X → Prop, lim_sequence S ∧ ∀ x, (∃ n, S n x) ↔ U x := by
  obtain ⟨a,ha⟩ := pop
  let S := fun n x => ∃ y, D n y ∧ ((U y ∧ x=y) ∨ (¬ U y ∧ x=a))
  refine ⟨S,?_,?_⟩
  · intro n
    obtain ⟨y,hy,only⟩ := d.1 n
    rcases test y (d.2.1 n y hy) with u|v
    · refine ⟨y,⟨y,hy,.inl ⟨u,rfl⟩⟩,?_⟩
      rintro w ⟨z,hz,alt⟩
      obtain rfl := only _ hz
      exact (alt.resolve_right (fun k => k.1 u)).2
    refine ⟨a,⟨y,hy,.inr ⟨v,rfl⟩⟩,?_⟩
    rintro w ⟨z,hz,alt⟩
    obtain rfl := only _ hz
    exact (alt.resolve_left (fun k => v k.1)).2
  intro x
  constructor
  · rintro ⟨_,_,_,⟨ux,rfl⟩|⟨_,rfl⟩⟩
    · exact ux
    exact ha
  intro ux
  obtain ⟨i,ix⟩ := d.2.2 x (inside x ux)
  exact ⟨i,x,ix,.inl ⟨ux,rfl⟩⟩

theorem lim_from_rise (h : rf_law Q e o) (s : Start Q e f o)
    {D : Nat → X → Prop} (d : lim_listing Q e f o D) (r : lim_rise Q e f o) :
    lub_decided Q e f o := by
  rintro U inside test pop ⟨b,fb,top⟩
  obtain ⟨S,seq,eq⟩ := lim_filter_listing d inside test pop
  have same (x : X) : lub_upper Q e f (fun y => ∃ n, S n y) x ↔ lub_upper Q e f U x := by
    exact and_congr Iff.rfl (forall_congr' fun y => imp_congr (eq y) Iff.rfl)
  have fixed : ∀ n z, S n z → Adjoint Q e f z z :=
    fun n z nz => cb_real s (inside z ((eq z).mp ⟨n,nz⟩))
  obtain ⟨a,up,least⟩ := lim_recover h s r S seq fixed ⟨b,(same b).mpr ⟨fb,top⟩⟩
  exact ⟨a,(same a).mp up,fun y hy => least y ((same y).mpr hy)⟩

#print axioms lim_peak
#print axioms lim_peak_monotone
#print axioms lim_peak_fixed
#print axioms lim_peak_exists
#print axioms lim_recover
#print axioms lim_filter_listing
#print axioms lim_from_rise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
