import ReturnBisectMid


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

variable {W : Nat → X → X → Prop} {i₀ j₀ : Nat}

/-- Read each interval from right to left. The two possible next
    intervals both have the same negative displacement, half the old one. -/
theorem dy_width_double (s : Start Q e f o) (step : dy_step Q e a b u v)
    (bw : Plus Q e f b w a) : ∃ z, Plus Q e f v z u ∧ Plus Q e f z z w := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨m,⟨d,ad,md⟩,side⟩ := step
  obtain ⟨z,dz⟩ := g.solve p.origin ad.2.1 (zero_axis p.origin)
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr dz).2.1
  obtain ⟨_,mz⟩ := g.sum_exists p.origin md.1 rz
  obtain ⟨_,bz⟩ := g.sum_exists p.origin ((p.incidence.projective_plus p.moves _ _ _).mpr bw).1 rz
  have ma : Plus Q e f m z a := p.plus_assoc
    ((p.incidence.projective_plus p.moves _ _ _).mp ad) dz mz (g.plus_zero ad.1 p.origin) ▸ mz
  have bm : Plus Q e f b z m := p.plus_assoc
    ((p.incidence.projective_plus p.moves _ _ _).mp md) dz bz (g.plus_zero md.1 p.origin) ▸ bz
  obtain ⟨_,zz⟩ := g.sum_exists p.origin rz rz
  refine ⟨z,?_,g.cancel p.origin (add_chain p bm zz ma) bw ▸ zz⟩
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ma
  exact bm

/-- The negative widths have least upper bound zero. If their supremum
    is c, doubling c gives another upper bound since every width is
    twice the next. Hence c ≤ c+c, and subtracting c gives 0 ≤ c. -/
theorem dy_width_zero (h : rf_law Q e o) (s : Start Q e f o) (r : lim_rise Q e f o)
    (path : dy_path Q e o W) (ft : Adjoint Q e f t t)
    (upper : ∀ n a b w, W n a b → Plus Q e f b w a → NormBelow Q e f w t) :
    NormBelow Q e f o t := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  let S := fun n w => ∃ a b, W n a b ∧ Plus Q e f b w a
  have seq : lim_sequence S := by
    intro n
    obtain ⟨a,b,ab,only⟩ := path.2.1 n
    obtain ⟨fa,fb,_⟩ := dy_valid s path ab
    obtain ⟨w,bw⟩ := g.solve p.origin fb.1 fa.1
    refine ⟨w,⟨a,b,ab,bw⟩,?_⟩
    rintro _ ⟨u,v,uv,vz⟩
    obtain ⟨rfl,rfl⟩ := only u v uv
    exact g.cancel p.origin vz bw
  have fixed : ∀ n z, S n z → Adjoint Q e f z z := by
    rintro _ _ ⟨_,_,ab,bw⟩
    obtain ⟨fa,fb,_⟩ := dy_valid s path ab
    exact norm_fixed_gap p fb fa bw
  have top : lub_upper Q e f (fun z => ∃ n, S n z) t := by
    refine ⟨ft,?_⟩
    rintro w ⟨n,a,b,ab,bw⟩
    exact upper n a b w ab bw
  obtain ⟨c,up,least⟩ := lim_recover h s r S seq fixed ⟨t,top⟩
  obtain ⟨k,cc⟩ := g.sum_exists p.origin up.1.1 up.1.1
  apply norm_trans p s.from_contact _ (least t top)
  apply (norm_add_iff p (g.plus_zero up.1.1 p.origin) cc).mp
  apply least k
  refine ⟨up.1.add p up.1 cc cc,?_⟩
  rintro w ⟨n,a,b,ab,bw⟩
  obtain ⟨u,v,uv,_⟩ := path.2.1 (n+1)
  obtain ⟨z,vz,zz⟩ := dy_width_double s (path.2.2 n a b u v ab uv) bw
  have nz : S (n+1) z := ⟨u,v,uv,vz⟩
  have zc := up.2 z ⟨n+1,nz⟩
  exact (lim_plus s (fixed _ _ nz) up.1 zz cc zc).1 zc

theorem dy_from_nested (s : Start Q e f o) (path : dy_path Q e o W)
    (le : i₀ ≤ j₀) (ab : W i₀ a b) (uv : W j₀ u v) :
    NormBelow Q e f a u ∧ NormBelow Q e f v b := by
  have p := s.1.spine
  induction le generalizing u v with
  | refl =>
    obtain ⟨_,_,_,only⟩ := path.2.1 i₀
    obtain ⟨rfl,rfl⟩ := only a b ab
    obtain ⟨rfl,rfl⟩ := only u v uv
    obtain ⟨fa,fb,_⟩ := dy_valid s path ab
    exact ⟨norm_refl p fa.1,norm_refl p fb.1⟩
  | @step j _ ih =>
    obtain ⟨x,y,xy,_⟩ := path.2.1 j
    obtain ⟨ax,yb⟩ := ih xy
    obtain ⟨fx,fy,lt⟩ := dy_valid s path xy
    obtain ⟨_,_,_,xm,my,only⟩ := dy_middle s fx fy lt
    obtain ⟨m,mid,side⟩ := path.2.2 j x y u v xy uv
    obtain rfl := only m mid
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ax,norm_trans p s.from_contact (lub_le s my) yb⟩
    exact ⟨norm_trans p s.from_contact ax (lub_le s xm),yb⟩

theorem dy_from_cross (s : Start Q e f o) (path : dy_path Q e o W)
    (ab : W i₀ a b) (uv : W j₀ u v) : NormBelow Q e f a v := by
  have p := s.1.spine
  rcases Nat.le_total i₀ j₀ with le|le
  · exact norm_trans p s.from_contact (dy_from_nested s path le ab uv).1
      (lub_le s (dy_valid s path uv).2.2)
  exact norm_trans p s.from_contact (lub_le s (dy_valid s path ab).2.2)
    (dy_from_nested s path le uv ab).2

/-- Any two common points bound one another. Their difference is
    an upper bound for every negative width. -/
theorem dy_width_compare (h : rf_law Q e o) (s : Start Q e f o) (r : lim_rise Q e f o)
    (path : dy_path Q e o W) (mx : dy_meets Q e W x) (my : dy_meets Q e W y) :
    NormBelow Q e f x y := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fx := norm_square_fixed p (lub_cone s
    ((norm_test p s.from_contact _ _).mp (mx 0 o e path.1).1))
  have fy := norm_square_fixed p (lub_cone s
    ((norm_test p s.from_contact _ _).mp (my 0 o e path.1).1))
  obtain ⟨t,xt⟩ := g.solve p.origin fx.1 fy.1
  apply (norm_add_iff p (g.plus_zero fx.1 p.origin) xt).mpr
  apply dy_width_zero h s r path (norm_fixed_gap p fx fy xt)
  intro n a b w ab bw
  have xb := (norm_test p s.from_contact _ _).mp (mx n a b ab).2
  have ay := (norm_test p s.from_contact _ _).mp (my n a b ab).1
  obtain ⟨_,xw⟩ := g.sum_exists p.origin fx.1
    ((p.incidence.projective_plus p.moves _ _ _).mpr bw).2.1
  apply (norm_add_iff p xw xt).mp
  exact norm_trans p s.from_contact
    ((norm_add_iff p (g.commute p.origin xw) (g.commute p.origin bw)).mpr xb) ay

/-- Each right endpoint bounds the full sequence of left endpoints.
    Their least upper bound therefore lies in every interval. -/
theorem dy_from (h : rf_law Q e o) (s : Start Q e f o) (r : lim_rise Q e f o) :
    dy_full Q e o := by
  intro W path
  have p := s.1.spine
  let S := fun n x => ∃ y, W n x y
  have seq : lim_sequence S := by
    intro n
    obtain ⟨a,b,ab,only⟩ := path.2.1 n
    refine ⟨a,⟨b,ab⟩,?_⟩
    rintro x ⟨y,xy⟩
    exact (only x y xy).1
  have fixed : ∀ n z, S n z → Adjoint Q e f z z := by
    rintro _ _ ⟨_,ab⟩
    exact (dy_valid s path ab).1
  have bound {j a b} (ab : W j a b) : lub_upper Q e f (fun z => ∃ n, S n z) b := by
    refine ⟨(dy_valid s path ab).2.1,?_⟩
    rintro _ ⟨_,_,uv⟩
    exact dy_from_cross s path uv ab
  obtain ⟨x,up,least⟩ := lim_recover h s r S seq fixed ⟨e,bound path.1⟩
  have mx : dy_meets Q e W x := by
    intro n a b ab
    exact ⟨(norm_test p s.from_contact _ _).mpr (up.2 a ⟨n,b,ab⟩),
      (norm_test p s.from_contact _ _).mpr (least b (bound ab))⟩
  exact ⟨x,mx,fun _ my => norm_antisymm p (dy_width_compare h s r path my mx)
    (dy_width_compare h s r path mx my)⟩

#print axioms dy_width_double
#print axioms dy_width_zero
#print axioms dy_from_nested
#print axioms dy_from_cross
#print axioms dy_width_compare
#print axioms dy_from
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
