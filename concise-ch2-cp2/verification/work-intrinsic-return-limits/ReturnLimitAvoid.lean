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

/-- Taking the middle third moves the left endpoint strictly forward,
    even when the current batch is empty. -/
theorem lim_avoid_strict (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (step : lub_avoid Q e f o U x y u v) : NormLess Q e x u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ow,xw,_⟩ := step
  have g := s.1.spine
  have xo := (Seed.moves g.incidence g.moves).plus_zero ax.1 g.origin
  exact (lub_add_shift s xo xw).mpr ow

/-- Track the left endpoint at each finite stage of the nested intervals
    inside the band from zero to one half. The resulting sequence is
    strictly increasing. Any supremum escapes every scheduled batch. -/
theorem lim_avoid (h : rf_law Q e o) (s : Start Q e f o)
    (B : Nat → X → Prop) (fin : ∀ n, Batch (B n))
    (fixed : ∀ n z, B n z → Adjoint Q e f z z) :
    ∃ S : Nat → X → Prop, lim_sequence S ∧
      (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) ∧
      (∀ n z w, S n z → S (n+1) w → NormLess Q e z w) ∧
      (∀ n z, B n z → (∃ u, S (n+1) u ∧ NormLess Q e z u) ∨
        ∃ v, lub_upper Q e f (fun z => ∃ n, S n z) v ∧ NormLess Q e v z) ∧
      ∀ a, lub_upper Q e f (fun z => ∃ n, S n z) a →
        (∀ b, lub_upper Q e f (fun z => ∃ n, S n z) b → NormBelow Q e f a b) →
        (∃ x, Projective.quadrance Q e true o x a) ∧ ∀ n, ¬ B n a := by
  have p := s.1.spine
  obtain ⟨y,ay,xy,ye⟩ := lub_nest_half s
  have ax := adjoint_zero p
  let D := fun n => lub_avoid Q e f o (B n)
  have step (n : Nat) {a b : X} (fa : Adjoint Q e f a a) (fb : Adjoint Q e f b b)
      (lt : NormLess Q e a b) := lub_avoid_step h s (fin n) (fixed n) fa fb lt
  let I := Nat.rec (motive := fun _ => X → X → Prop)
    (fun a b => a=o ∧ b=y) (fun n old u v => ∃ a b, old a b ∧ D n a b u v)
  have start : I 0 o y := ⟨rfl,rfl⟩
  have stages (n : Nat) :
      ∃ a b, I n a b ∧ Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ NormLess Q e a b ∧
        ∀ u v, I n u v → u=a ∧ v=b := by
    induction n with
    | zero => exact ⟨o,y,start,ax,ay,xy,fun _ _ q => q⟩
    | succ n ih =>
      obtain ⟨a,b,ab,fa,fb,lt,pin⟩ := ih
      obtain ⟨u,v,next,fu,fv,uv,_,_,_,uniq⟩ := step n fa fb lt
      refine ⟨u,v,⟨a,b,ab,next⟩,fu,fv,uv,?_⟩
      rintro r t ⟨i,j,ij,rt⟩
      obtain ⟨rfl,rfl⟩ := pin i j ij
      exact uniq r t rt
  have valid {n : Nat} {a b : X} (i : I n a b) :
      Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ NormLess Q e a b := by
    obtain ⟨_,_,_,fa,fb,lt,pin⟩ := stages n
    obtain ⟨rfl,rfl⟩ := pin a b i
    exact ⟨fa,fb,lt⟩
  have nested {n m : Nat} (le : n ≤ m) :
      ∀ {a b u v}, I n a b → I m u v → NormBelow Q e f a u ∧ NormBelow Q e f v b := by
    induction le with
    | refl =>
      intro a b u v ab uv
      obtain ⟨_,_,_,fa,fb,_,pin⟩ := stages n
      obtain ⟨rfl,rfl⟩ := pin a b ab
      obtain ⟨rfl,rfl⟩ := pin u v uv
      exact ⟨norm_refl p fa.1,norm_refl p fb.1⟩
    | @step m _ ih =>
      rintro a b u v ab ⟨i,j,ij,next⟩
      obtain ⟨ai,jb⟩ := ih ab ij
      obtain ⟨fi,fj,lt⟩ := valid ij
      obtain ⟨_,_,_,_,_,_,iu,vj,_,pin⟩ := step m fi fj lt
      obtain ⟨rfl,rfl⟩ := pin u v next
      exact ⟨norm_trans p s.from_contact ai iu,norm_trans p s.from_contact vj jb⟩
  let U := fun a => ∃ n b, I n a b
  have upper {m : Nat} {u v : X} (uv : I m u v) : lub_upper Q e f U v := by
    refine ⟨(valid uv).2.1,?_⟩
    rintro a ⟨n,b,ab⟩
    rcases Nat.le_total n m with nm|mn
    · exact norm_trans p s.from_contact (nested nm ab uv).1 (lub_le s (valid uv).2.2)
    exact norm_trans p s.from_contact (lub_le s (valid ab).2.2) (nested mn uv ab).2
  let S := fun n a => ∃ b, I n a b
  have seq : lim_sequence S := by
    intro n
    obtain ⟨a,b,ab,_,_,_,pin⟩ := stages n
    exact ⟨a,⟨b,ab⟩,fun w ⟨v,wv⟩ => (pin _ _ wv).1⟩
  have first := upper (m:=0) (u:=o) start
  have sides : ∀ n z, B n z → (∃ u, S (n+1) u ∧ NormLess Q e z u) ∨
      ∃ v, lub_upper Q e f U v ∧ NormLess Q e v z := by
    intro n z hit
    obtain ⟨a,b,ab,fa,fb,lt,_⟩ := stages n
    obtain ⟨u,v,next,fu,fv,_,_,_,avoid,_⟩ := step n fa fb lt
    have uv : I (n+1) u v := ⟨a,b,ab,next⟩
    have fz := fixed n z hit
    rcases lub_cases h s fz fu with zu|uz
    · exact .inl ⟨u,⟨v,uv⟩,zu⟩
    exact .inr ⟨v,upper (m:=n+1) (u:=u) uv,(lub_cases h s fv fz).resolve_right (avoid z hit uz)⟩
  refine ⟨S,seq,?_,?_,sides,?_⟩
  · rintro n z ⟨b,zb⟩
    have oz := (nested (Nat.zero_le n) (a:=o) (b:=y) start zb).1
    have zy := first.2 z ⟨n,b,zb⟩
    exact (lub_radial s).mpr ⟨(valid zb).1,oz,norm_strict_right p s.from_contact zy ye⟩
  · rintro n z w sz ⟨v,a,b,ab,next⟩
    obtain ⟨r,_,pin⟩ := seq n
    have eq := (pin a ⟨b,ab⟩).trans (pin z sz).symm
    exact eq ▸ lim_avoid_strict s (valid ab).1 next
  intro z bound least
  refine ⟨(lub_radial s).mpr ⟨bound.1,bound.2 o ⟨0,y,start⟩,
    norm_strict_right p s.from_contact (least y first) ye⟩,?_⟩
  intro n hit
  rcases sides n z hit with ⟨u,hu,zu⟩|⟨v,up,vz⟩
  · exact lub_absurd s zu (bound.2 u ⟨n+1,hu⟩)
  exact lub_absurd s vz (least v up)

#print axioms lim_avoid_strict
#print axioms lim_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
