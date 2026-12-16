import ReturnCompletionInverse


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

/-- The reciprocal of the doubled unit lies strictly between the marks. -/
theorem lub_nest_half (s : Start Q e f o) :
    ∃ a, Adjoint Q e f a a ∧ NormLess Q e o a ∧ NormLess Q e a e := by
  have p := s.1.spine
  have re : Radial Q e e := .inl rfl
  have se : SquareValue Q e f e := ⟨e,e,adjoint_unit p,p.unit_right re⟩
  have oe := lub_lt s (lub_nonneg s se) (fun eq => p.unit (eq ▸ p.origin))
  obtain ⟨d,ee⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have ed := lub_lt s (show NormBelow Q e f e d from ⟨e,se,ee⟩)
    ((norm_strict p ee).mpr p.unit)
  have od := lub_lt s (norm_trans p s.from_contact (lub_le s oe) (lub_le s ed))
    (fun eq => lub_absurd s oe (eq.symm ▸ lub_le s ed : NormBelow Q e f e o))
  obtain ⟨a,_,_,da,_,_⟩ := p.two_sided_inverse ee.1 (lub_live s od)
  have oa := lub_pos_inv s od da
  exact ⟨a,norm_square_fixed p (lub_cone s (lub_le s oa)),oa,
    (lub_inv_lt s oe od (p.unit_right re) da).mp ed⟩

/-- A deterministic refinement gives a unique pair of endpoints at every
    finite stage. Take the supremum of all left endpoints. Every right
    endpoint bounds them, so the supremum avoids each excluded batch.
    The finite traces are propositions, without a choice of an infinite path. -/
theorem lub_nest_cut (s : Start Q e f o)
    (S : Nat → X → Prop) (D : Nat → X → X → X → X → Prop)
    (step : ∀ (n : Nat) {x y}, Adjoint Q e f x x → Adjoint Q e f y y → NormLess Q e x y →
      ∃ u v, D n x y u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧ NormLess Q e u v ∧
        NormBelow Q e f x u ∧ NormBelow Q e f v y ∧
        (∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False) ∧
        ∀ r t, D n x y r t → r=u ∧ t=v)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ U, U x ∧ lub_upper Q e f U y ∧
      (∀ a, U a → Adjoint Q e f a a ∧ NormBelow Q e f x a) ∧
      ∀ n, ∃ u v, U u ∧ lub_upper Q e f U v ∧
        ∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False := by
  have p := s.1.spine
  let I := Nat.rec (motive := fun _ => X → X → Prop)
    (fun a b => a=x ∧ b=y) (fun n old u v => ∃ a b, old a b ∧ D n a b u v)
  have start : I 0 x y := ⟨rfl,rfl⟩
  have stages (n : Nat) :
      ∃ a b, I n a b ∧ Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ NormLess Q e a b ∧
        ∀ u v, I n u v → u=a ∧ v=b := by
    induction n with
    | zero => exact ⟨x,y,start,ax,ay,xy,fun _ _ q => q⟩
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
  refine ⟨U,⟨0,y,start⟩,upper (m:=0) (u:=x) start,?_,?_⟩
  · rintro a ⟨n,b,ab⟩
    exact ⟨(valid ab).1,(nested (Nat.zero_le n) (a:=x) (b:=y) start ab).1⟩
  intro n
  obtain ⟨a,b,ab,fa,fb,lt,_⟩ := stages n
  obtain ⟨u,v,next,_,_,_,_,_,avoid,_⟩ := step n fa fb lt
  have uv : I (n+1) u v := ⟨a,b,ab,next⟩
  exact ⟨u,v,⟨n+1,v,uv⟩,upper (m := n+1) (u := u) uv,avoid⟩

theorem lub_nest_exclude {S : Nat → X → Prop}
    (avoid : ∀ n, ∃ u v, U u ∧ lub_upper Q e f U v ∧
      ∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False)
    (bound : lub_upper Q e f U z) (least : ∀ b, lub_upper Q e f U b → NormBelow Q e f z b) :
    ∀ n, ¬ S n z := by
  intro n hit
  obtain ⟨u,v,left,right,no⟩ := avoid n
  exact no z hit (bound.2 u left) (least v right)

theorem lub_nest_band (s : Start Q e f o) (c : lub_complete Q e f)
    (S : Nat → X → Prop) (D : Nat → X → X → X → X → Prop)
    (step : ∀ (n : Nat) {x y}, Adjoint Q e f x x → Adjoint Q e f y y → NormLess Q e x y →
      ∃ u v, D n x y u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧ NormLess Q e u v ∧
        NormBelow Q e f x u ∧ NormBelow Q e f v y ∧
        (∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False) ∧
        ∀ r t, D n x y r t → r=u ∧ t=v)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ z, Adjoint Q e f z z ∧ NormBelow Q e f x z ∧ NormBelow Q e f z y ∧
      ∀ n, ¬ S n z := by
  obtain ⟨U,xu,up,fix,avoid⟩ := lub_nest_cut s S D step ax ay xy
  obtain ⟨z,bound,least⟩ := c U (fun _ a => (fix _ a).1) ⟨x,xu⟩ ⟨y,up⟩
  exact ⟨z,bound.1,bound.2 x xu,least y up,lub_nest_exclude avoid bound least⟩

theorem lub_nest (h : rf_law Q e o) (s : Start Q e f o) (c : lub_complete Q e f)
    (S : Nat → X → Prop) (D : Nat → X → X → X → X → Prop)
    (step : ∀ (n : Nat) {x y}, Adjoint Q e f x x → Adjoint Q e f y y → NormLess Q e x y →
      ∃ u v, D n x y u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧ NormLess Q e u v ∧
        NormBelow Q e f x u ∧ NormBelow Q e f v y ∧
        (∀ z, S n z → NormBelow Q e f u z → NormBelow Q e f z v → False) ∧
        ∀ r t, D n x y r t → r=u ∧ t=v) :
    ∃ z, Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormLess Q e z e ∧ ∀ n, ¬ S n z := by
  have p := s.1.spine
  obtain ⟨a,fa,oa,ae⟩ := lub_nest_half s
  obtain ⟨z,fz,oz,za,skip⟩ := lub_nest_band s c S D step (adjoint_zero p) fa oa
  have ze := (lub_cases h s fz (adjoint_unit p)).resolve_right
    (fun ez => lub_absurd s ae (norm_trans p s.from_contact ez za))
  exact ⟨z,fz,oz,ze,skip⟩

#print axioms lub_nest_half
#print axioms lub_nest_cut
#print axioms lub_nest_exclude
#print axioms lub_nest_band
#print axioms lub_nest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
