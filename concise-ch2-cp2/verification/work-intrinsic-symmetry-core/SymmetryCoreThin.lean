import SymmetryTrackEntry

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

/-- Give one point an additional name. The new relation ignores that name. -/
def sc_thin_name (f : X) (x : Option X) : X := x.getD f

def sc_thin_pull (f : X) (Q : X → X → Prop) (x y : Option X) :=
  Q (sc_thin_name f x) (sc_thin_name f y)

def sc_thin_down (f : X) (D : Option X → Option X → Prop) (x y : X) :=
  ∃ a b, sc_thin_name f a=x ∧ sc_thin_name f b=y ∧ D a b

variable {a' b' c' k' x' y' z' t' u' v' : Option X}
variable {D' M' N' : Option X → Option X → Prop}
local notation "πf" => sc_thin_name f
local notation "R" => sc_thin_pull f Q

theorem sc_thin_fails : ¬ Thin R := by
  intro h
  have row : SameRow R none (some f) := fun _ => Iff.rfl
  apply h row
  intro eq
  exact Eq.mp (congrArg (fun a : Option X => Option.casesOn (motive:=fun _ => Prop) a True (fun _ => False)) eq) True.intro

theorem sc_thin_origin (x' : Option X) : Origin R x' ↔ Origin Q (πf x') :=
  ⟨fun h z => h (some z),fun h z => h (πf z)⟩

theorem sc_thin_row (x' y' : Option X) :
    SameRow R x' y' ↔ SameRow Q (πf x') (πf y') :=
  ⟨fun h z => h (some z),fun h z => h (πf z)⟩

theorem sc_thin_radial (r : Radial R x' y') : Radial Q (πf x') (πf y') :=
  r.imp (congrArg πf) (fun n ⟨z,h,k⟩ => n ⟨some z,h,k⟩)

theorem sc_thin_ray (r : Radial Q (πf x') y) : ∃ b', πf b'=y ∧ Radial R x' b' := by
  rcases r with h|n
  · exact ⟨x',h,.inl rfl⟩
  exact ⟨some y,rfl,.inr fun ⟨z,h,k⟩ => n ⟨πf z,h,k⟩⟩

theorem sc_thin_same (k' x' y' : Option X) :
    Same R k' x' y' ↔ Same Q (πf k') (πf x') (πf y') := by
  constructor
  · intro h t rt
    obtain ⟨u,rfl,r⟩ := sc_thin_ray rt
    exact h u r
  exact fun h t r => h (πf t) (sc_thin_radial r)

theorem sc_thin_quiet (x' y' : Option X) :
    sx_quiet R x' y' ↔ sx_quiet Q (πf x') (πf y') := by
  constructor
  · intro h t rt
    obtain ⟨u,rfl,r⟩ := sc_thin_ray rt
    exact h u r
  exact fun h t r => h (πf t) (sc_thin_radial r)

theorem sc_thin_aligned (x' y' : Option X) :
    Aligned R x' y' ↔ Aligned Q (πf x') (πf y') := by
  constructor
  · rintro ⟨t,r,h⟩
    exact ⟨πf t,sc_thin_radial r,(sc_thin_row _ _).mp h⟩
  rintro ⟨t,r,h⟩
  obtain ⟨u,rfl,b⟩ := sc_thin_ray r
  exact ⟨u,b,(sc_thin_row _ _).mpr h⟩

theorem sc_thin_unique (s : Start Q e f o) (ra : Radial Q e (πf x')) :
    x'=some (πf x') := by
  cases x' with
  | some => rfl
  | none =>
    have p := (start_iff.mp s).realizes.spine
    have q : Same Q f o f := (p.change ra p.upright o f).mpr p.high
    exact (p.upright fun _ hit => p.origin _ ((p.separate p.high q _).mpr hit)).elim

theorem sc_thin_down_probe (p : Dilation R D') : Dilation Q (sc_thin_down f D') := by
  constructor
  · intro x
    obtain ⟨b,h⟩ := p.total (some x)
    exact ⟨πf b,some x,b,rfl,rfl,h⟩
  · rintro _ _ ⟨a,b,rfl,rfl,h⟩
    exact sc_thin_radial (p.ray h)
  rintro k _ _ _ _ nk h ⟨x,y,rfl,rfl,a⟩ ⟨u,v,rfl,rfl,b⟩
  exact (sc_thin_same (f:=f) (Q:=Q) (some k) y v).mp
    (p.compatible (fun z => nk ((sc_thin_origin _).mp z)) ((sc_thin_same _ _ _).mpr h) a b)

theorem sc_thin_down_hit (sy : ∀ x y, Q x y → Q y x) (p : Dilation R D')
    (x' y' : Option X) :
    ProbeHit R D' x' y' ↔ ProbeHit Q (sc_thin_down f D') (πf x') (πf y') := by
  constructor
  · rintro ⟨b,h,hit⟩
    exact ⟨πf b,⟨y',b,rfl,rfl,h⟩,hit⟩
  rintro ⟨_,⟨a,b,ha,rfl,ab⟩,hit⟩
  obtain ⟨w,yw⟩ := p.total y'
  have nx : ¬ Origin R x' := fun z => z b hit
  have same : Same R x' a y' := by
    apply (sc_thin_same _ _ _).mpr
    rw [ha]
    exact fun _ _ => Iff.rfl
  exact ⟨w,yw,sy _ _ ((p.compatible nx same ab yw x' (.inl rfl)).mp (sy _ _ hit))⟩

theorem sc_thin_probes (sy : ∀ x y, Q x y → Q y x) (x' y' u' v' : Option X) :
    SameProbes R x' y' u' v' ↔ SameProbes Q (πf x') (πf y') (πf u') (πf v') := by
  constructor
  · intro h D p
    let E := fun a b : Option X => D (πf a) (πf b) ∧ Radial R a b
    have j : Dilation R E := by
      constructor
      · intro a
        obtain ⟨b,ab⟩ := p.total (πf a)
        obtain ⟨v,rfl,r⟩ := sc_thin_ray (p.ray ab)
        exact ⟨v,ab,r⟩
      · exact fun a => a.2
      intro k x y u v nk a m n
      exact (sc_thin_same _ _ _).mpr
        (p.compatible (fun z => nk ((sc_thin_origin _).mpr z)) ((sc_thin_same _ _ _).mp a) m.1 n.1)
    have test (a b : Option X) : ProbeHit R E a b ↔ ProbeHit Q D (πf a) (πf b) := by
      constructor
      · rintro ⟨w,⟨m,_⟩,h⟩
        exact ⟨πf w,m,h⟩
      rintro ⟨_,m,k⟩
      obtain ⟨v,rfl,r⟩ := sc_thin_ray (p.ray m)
      exact ⟨v,⟨m,r⟩,k⟩
    exact (test x' y').symm.trans ((h E j).trans (test u' v'))
  intro h D' p
  exact (sc_thin_down_hit sy p x' y').trans
    ((h _ (sc_thin_down_probe p)).trans (sc_thin_down_hit sy p u' v').symm)

theorem sc_thin_up_total (p : ∀ x, ∃ y, M x y) (x : Option X) :
    ∃ y, sc_thin_pull f M x y := by
  obtain ⟨b,h⟩ := p (πf x)
  exact ⟨some b,h⟩

theorem sc_thin_up_onto (p : ∀ y, ∃ x, M x y) (y : Option X) :
    ∃ x, sc_thin_pull f M x y := by
  obtain ⟨a,h⟩ := p (πf y)
  exact ⟨some a,h⟩

theorem sc_thin_up_line (p : LineMotion Q M) : LineMotion R (sc_thin_pull f M) := by
  refine ⟨sc_thin_up_total p.1,sc_thin_up_onto p.2.1,?_⟩
  intro x y h k
  exact (sc_thin_aligned _ _).trans ((p.2.2 h (πf k)).trans (sc_thin_aligned _ _).symm)

theorem sc_thin_down_line (p : LineMotion R M') : LineMotion Q (sc_thin_down f M') := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨b,h⟩ := p.1 (some x)
    exact ⟨πf b,some x,b,rfl,rfl,h⟩
  · intro y
    obtain ⟨a,h⟩ := p.2.1 (some y)
    exact ⟨πf a,a,some y,rfl,rfl,h⟩
  rintro _ _ ⟨x,y,rfl,rfl,h⟩ k
  exact (sc_thin_aligned (Q:=Q) (f:=f) (some k) x).symm.trans
    ((p.2.2 h (some k)).trans (sc_thin_aligned _ _))

theorem sc_thin_up_pair (sy : ∀ x y, Q x y → Q y x) (p : rl_pair Q M N) :
    rl_pair R (sc_thin_pull f M) (sc_thin_pull f N) := by
  refine ⟨sc_thin_up_line p.1,sc_thin_up_line p.2.1,?_⟩
  intro x y u v m n
  exact ⟨(sc_thin_probes sy _ _ _ _).mpr (p.2.2 m n).1,
    (sc_thin_probes sy _ _ _ _).mpr (p.2.2 m n).2⟩

theorem sc_thin_down_pair (sy : ∀ x y, Q x y → Q y x) (p : rl_pair R M' N') :
    rl_pair Q (sc_thin_down f M') (sc_thin_down f N') := by
  refine ⟨sc_thin_down_line p.1,sc_thin_down_line p.2.1,?_⟩
  rintro _ _ _ _ ⟨x,u,rfl,rfl,m⟩ ⟨y,v,rfl,rfl,n⟩
  exact ⟨(sc_thin_probes sy _ _ _ _).mp (p.2.2 m n).1,
    (sc_thin_probes sy _ _ _ _).mp (p.2.2 m n).2⟩

theorem sc_thin_round (s : Start Q e f o) (rep : rl_round Q e o) :
    rl_round R (some e) (some o) := by
  have sy := (sx_env_of s).1
  intro a ra
  have r : Radial Q e (πf a) := sc_thin_radial ra
  have aeq := sc_thin_unique s r
  rcases rep _ r with h|⟨z,pin⟩
  · exact .inl (aeq.trans (congrArg some h))
  refine .inr ⟨some z,?_⟩
  intro b
  constructor
  · rintro ⟨M,N,p,m,n⟩
    have eq : πf b = πf a := (pin _).mp
      ⟨_,_,sc_thin_down_pair sy p,⟨_,_,rfl,rfl,m⟩,⟨_,_,rfl,rfl,n⟩⟩
    have rb : Radial Q e (πf b) := eq.symm ▸ r
    exact (sc_thin_unique s rb).trans ((congrArg some eq).trans aeq.symm)
  rintro rfl
  obtain ⟨M,N,p,m,n⟩ := (pin _).mpr rfl
  exact ⟨_,_,sc_thin_up_pair (f:=f) sy p,m,n⟩

theorem sc_thin_up_step (h : sx_step Q e o) : sx_step R (some e) (some o) := by
  obtain ⟨M,a,p,ao,oe,ae,res⟩ := h
  refine ⟨sc_thin_pull f M,some a,⟨sc_thin_up_total p.total,sc_thin_up_onto p.onto,?_⟩,
    ao,oe,ae,?_⟩
  · intro k x y u v nk m n
    have n' : ¬ Origin Q (πf k) := fun z => nk ((sc_thin_origin _).mpr z)
    exact (sc_thin_same _ _ _).trans ((p.compare n' m n).trans (sc_thin_same _ _ _).symm)
  intro k q nk x y a
  exact (sc_thin_same _ _ _).mpr
    (res _ ((sc_thin_quiet _ _).mp q) (fun z => nk ((sc_thin_origin _).mpr z)) _ _ a)

theorem sc_thin_up_motion (sy : ∀ x y, Q x y → Q y x) (p : ProbeSymmetry Q D) :
    ProbeSymmetry R (sc_thin_pull f D) :=
  ⟨sc_thin_up_total p.1,sc_thin_up_onto p.2.1,fun a b =>
    (sc_thin_probes sy _ _ _ _).mpr (p.2.2 a b)⟩

theorem sc_thin_return (s : Start Q e f o) : sx_return R (some e) := by
  apply sx_fold
  intro z
  have two := sn_cycle s e (πf z) (sx_mark (sx_env_of s))
  constructor
  · rintro ⟨y,n,q,r⟩
    exact (sc_thin_aligned _ _).mpr (two.mp ⟨πf y,
      fun h => n ((sc_thin_origin _).mpr h),(sc_thin_quiet _ _).mp q,(sc_thin_quiet _ _).mp r⟩)
  intro al
  obtain ⟨y,n,q,r⟩ := two.mpr ((sc_thin_aligned _ _).mp al)
  exact ⟨some y,fun h => n ((sc_thin_origin _).mp h),
    (sc_thin_quiet _ _).mpr q,(sc_thin_quiet _ _).mpr r⟩

/-- Even the origin is unique in the copied graph. -/
theorem sc_thin_zero (s : Start Q e f o) (h : Origin R x') : x'=some o := by
  have p := (start_iff.mp s).realizes.spine
  have z := (sc_thin_origin _).mp h
  have r : Radial Q e (πf x') := .inr fun ⟨a,_,k⟩ => z a k
  exact (sc_thin_unique s r).trans (congrArg some (p.pin z))

/-- All other tests, including exact repeated motion and the alternative
    of a hit or silence, survive an extra name for the transverse mark. -/
theorem sc_thin_copy (s : Start Q e f o) (rep : rl_round Q e o) :
    (∀ x y, R x y → R y x) ∧ Origin R (some o) ∧ (∀ x, Origin R x → x=some o) ∧
    sx_step R (some e) (some o) ∧
    (∀ x, ∃ y D, ProbeSymmetry R D ∧ D x y ∧ Aligned R (some e) y) ∧
    (∀ x, (∃ t, Radial R (some e) t ∧ R x t) ∨ sx_quiet R (some e) x) ∧
    sx_return R (some e) ∧ rl_round R (some e) (some o) ∧ ¬ Thin R := by
  obtain ⟨sy,_,ho,m,turn,d⟩ := sx_env_of s
  refine ⟨fun _ _ => sy _ _,(sc_thin_origin _).mpr ho,fun _ => sc_thin_zero s,
    sc_thin_up_step m,?_,?_,sc_thin_return s,sc_thin_round s rep,sc_thin_fails⟩
  · intro x
    obtain ⟨a,D,p,h,t⟩ := turn (πf x)
    exact ⟨some a,_,sc_thin_up_motion sy p,h,(sc_thin_aligned _ _).mpr t⟩
  intro x
  rcases d (πf x) with ⟨t,r,h⟩|q
  · obtain ⟨u,rfl,a⟩ := sc_thin_ray (f:=f) (x':=some e) r
    exact .inl ⟨u,a,h⟩
  exact .inr ((sc_thin_quiet _ _).mpr q)

theorem sc_thin_counterexample :
    ∃ (Y : Type) (P : Y → Y → Prop) (e o : Y),
      (∀ x y, P x y → P y x) ∧ Origin P o ∧ (∀ x, Origin P x → x=o) ∧
      sx_step P e o ∧
      (∀ x, ∃ y D, ProbeSymmetry P D ∧ D x y ∧ Aligned P e y) ∧
      (∀ x, (∃ t, Radial P e t ∧ P x t) ∨ sx_quiet P e x) ∧
      sx_return P e ∧ rl_round P e o ∧ ¬ Thin P := by
  obtain ⟨Y,P,a,b,c,_,_,_,rep,st,_⟩ := sx_exists
  exact ⟨Option Y,sc_thin_pull b P,some a,some c,sc_thin_copy st rep⟩

#print axioms sc_thin_name
#print axioms sc_thin_pull
#print axioms sc_thin_down
#print axioms sc_thin_fails
#print axioms sc_thin_origin
#print axioms sc_thin_row
#print axioms sc_thin_radial
#print axioms sc_thin_ray
#print axioms sc_thin_same
#print axioms sc_thin_quiet
#print axioms sc_thin_aligned
#print axioms sc_thin_unique
#print axioms sc_thin_down_probe
#print axioms sc_thin_down_hit
#print axioms sc_thin_probes
#print axioms sc_thin_up_total
#print axioms sc_thin_up_onto
#print axioms sc_thin_up_line
#print axioms sc_thin_down_line
#print axioms sc_thin_up_pair
#print axioms sc_thin_down_pair
#print axioms sc_thin_round
#print axioms sc_thin_up_step
#print axioms sc_thin_up_motion
#print axioms sc_thin_return
#print axioms sc_thin_zero
#print axioms sc_thin_copy
#print axioms sc_thin_counterexample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

