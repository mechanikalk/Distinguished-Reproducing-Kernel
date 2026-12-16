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

/-- Stop at the first batch member strictly to the right of x, or at y
    if that comes first. Keep the closed middle third of this gap. -/
def lub_avoid (Q : X → X → Prop) (e f o : X) (U : X → Prop) (x y u v : X) :=
  ∃ z d k l w, (z=y ∨ U z) ∧ NormLess Q e x z ∧
    (∀ a, (a=y ∨ U a) → NormLess Q e x a → NormBelow Q e f z a) ∧
    Plus Q e f x d z ∧ Plus Q e f e e k ∧ Plus Q e f k e l ∧
    Times Q e f w l d ∧ NormLess Q e o w ∧ Plus Q e f x w u ∧ Plus Q e f u w v

theorem lub_avoid_first (h : rf_law Q e o) (s : Start Q e f o)
    (batch : Batch U) (fixed : ∀ z, U z → Adjoint Q e f z z)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ z, (z=y ∨ U z) ∧ NormLess Q e x z ∧
      ∀ a, (a=y ∨ U a) → NormLess Q e x a → NormBelow Q e f z a := by
  have p := s.1.spine
  obtain ⟨V,fin,eq⟩ := batch
  have first : ∃ z, (z=y ∨ V z) ∧ NormLess Q e x z ∧
      ∀ a, (a=y ∨ V a) → NormLess Q e x a → NormBelow Q e f z a := by
    refine fin (fun S => (∀ z, S z → Adjoint Q e f z z) →
      ∃ z, (z=y ∨ S z) ∧ NormLess Q e x z ∧
        ∀ a, (a=y ∨ S a) → NormLess Q e x a → NormBelow Q e f z a) ?_ ?_
      (fun z vz => fixed z ((eq z).mpr vz))
    · intro _
      refine ⟨y,.inl rfl,xy,?_⟩
      rintro a (rfl|bad) _
      · exact norm_refl p ay.1
      exact bad.elim
    intro S b ih fix
    obtain ⟨z,hz,xz,lo⟩ := ih (fun a ha => fix a (.inl ha))
    have az : Adjoint Q e f z z := hz.elim (fun zy => zy.symm ▸ ay) (fun sz => fix _ (.inl sz))
    have ab := fix b (.inr rfl)
    have keep (le : NormLess Q e x b → NormBelow Q e f z b) :
        ∀ a, (a=y ∨ S a ∨ a=b) → NormLess Q e x a → NormBelow Q e f z a := by
      rintro a (l|r|rfl) xa
      · exact lo _ (.inl l) xa
      · exact lo _ (.inr r) xa
      exact le xa
    have mem : z=y ∨ S z ∨ z=b := hz.elim Or.inl (fun sz => .inr (.inl sz))
    rcases lub_cases h s ax ab with xb|bx
    · rcases lub_total h s az ab with zb|bz
      · exact ⟨z,mem,xz,keep (fun _ => zb)⟩
      refine ⟨b,.inr (.inr rfl),xb,?_⟩
      rintro a (l|r|rfl) xa
      · exact norm_trans p s.from_contact bz (lo _ (.inl l) xa)
      · exact norm_trans p s.from_contact bz (lo _ (.inr r) xa)
      exact norm_refl p ab.1
    exact ⟨z,mem,xz,keep (fun xb => False.elim (lub_absurd s xb bx))⟩
  obtain ⟨z,hz,xz,lo⟩ := first
  exact ⟨z,(or_congr Iff.rfl (eq z)).mpr hz,xz,
    fun a ha => lo _ ((or_congr Iff.rfl (eq a)).mp ha)⟩

/-- The same endpoints and batch always produce the same smaller interval,
    independently of how the batch was enumerated. -/
theorem lub_avoid_step (h : rf_law Q e o) (s : Start Q e f o)
    (batch : Batch U) (fixed : ∀ z, U z → Adjoint Q e f z z)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (xy : NormLess Q e x y) :
    ∃ u v, lub_avoid Q e f o U x y u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧
      NormLess Q e u v ∧ NormBelow Q e f x u ∧ NormBelow Q e f v y ∧
      (∀ z, U z → NormBelow Q e f u z → NormBelow Q e f z v → False) ∧
      ∀ r t, lub_avoid Q e f o U x y r t → r=u ∧ t=v := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨z,hz,xz,lo⟩ := lub_avoid_first h s batch fixed ax ay xy
  obtain ⟨d,sd,xd⟩ := lub_le s xz
  have nd := (norm_strict p xd).mp xz.2
  have re : Radial Q e e := .inl rfl
  obtain ⟨k,ee⟩ := g.sum_exists p.origin re re
  obtain ⟨l,ke⟩ := g.sum_exists p.origin ee.1 re
  have se := unit_square p
  have sk := square_sum p s.from_contact se se ee
  have nk := norm_sum_live p se se p.unit ee
  have sl := square_sum p s.from_contact sk se ke
  have nl := norm_sum_live p sk se nk ke
  obtain ⟨w,rw,wl,single⟩ := p.divide_right ke.1 nl (norm_square_fixed p sd).1
  have sw := square_remove p (unit_central (cx_ab s)) sl nl (cx_ab s wl) sd
  have nw := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr wl) nd).1
  have ow := lub_lt s (lub_nonneg s sw) (fun eq => nw (eq ▸ p.origin))
  obtain ⟨_,wk⟩ := p.product rw ee.1
  have we := p.unit_right rw
  have ww := p.left_dist ee we we wk
  have triple := p.left_dist ke wk we wl
  obtain ⟨u,xw⟩ := g.sum_exists p.origin ax.1 rw
  obtain ⟨v,uw⟩ := g.sum_exists p.origin xw.1 rw
  obtain ⟨_,vw⟩ := g.sum_exists p.origin uw.1 rw
  have vz : Plus Q e f v w z := p.plus_assoc (add_chain p xw ww uw) triple vw xd ▸ vw
  have aw := norm_square_fixed p sw
  have au := ax.add p aw xw xw
  have av := au.add p aw uw uw
  have xu := lub_lt s ⟨_,sw,xw⟩ ((norm_strict p xw).mpr nw)
  have uv := lub_lt s ⟨_,sw,uw⟩ ((norm_strict p uw).mpr nw)
  have lt := lub_lt s ⟨_,sw,vz⟩ ((norm_strict p vz).mpr nw)
  refine ⟨u,v,⟨z,d,k,l,w,hz,xz,lo,xd,ee,ke,wl,ow,xw,uw⟩,au,av,uv,lub_le s xu,
    norm_trans p s.from_contact (lub_le s lt) (lo y (.inl rfl) xy),?_,?_⟩
  · intro a ha ua av'
    have za := lo a (.inr ha) (norm_strict_left p s.from_contact xu ua)
    exact lub_absurd s lt (norm_trans p s.from_contact za av')
  rintro r t ⟨z',d',k',l',w',hz',xz',lo',xd',ee',ke',wl',_,xw',uw'⟩
  obtain rfl := norm_antisymm p (lo z' hz' xz') (lo' z hz xz)
  obtain rfl := g.cancel p.origin xd xd'
  obtain rfl := g.single p.origin ee ee'
  obtain rfl := g.single p.origin ke ke'
  obtain rfl := single _ wl'
  obtain rfl := g.single p.origin xw xw'
  exact ⟨rfl,g.single p.origin uw' uw⟩

#print axioms lub_avoid
#print axioms lub_avoid_first
#print axioms lub_avoid_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
