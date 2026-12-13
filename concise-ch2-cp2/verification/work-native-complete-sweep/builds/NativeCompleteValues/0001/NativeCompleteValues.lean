import NativeHomogeneousDual

/-! The two spread calibrations are independent of the chosen normal perpendicular pair. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem normal_axes (p : Spine Q e f o) (a : Anchor Q e) :
    Normal Q e ∧ Normal Q f ∧ Same Q e o f := by
  obtain ⟨_,_,ho,_,sum,hit⟩ := a
  have u : Normal Q e := ⟨_,_,ho,sum,hit⟩
  obtain ⟨_,d,ef,_⟩ := p.exchange
  exact ⟨u,normal_image d ef u,p.high⟩

theorem normal_form (p : Spine Q e f o) (a : Anchor Q e) (u : Normal Q x)
    (inc : Plus Q e f e e k) : Projective.form Q e true x x k :=
  ⟨_,normal_pair p a u,(p.incidence.projective_plus p.moves _ _ _).mpr inc⟩

theorem normal_spread (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (x y s : X) : ShearSpread Q e f o x y s ↔ Projective.spread Q e true x y s :=
  exists_congr fun q => shear_metric p a c (row_factor p a) x y q s

theorem normal_start (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (u : Normal Q x) (s : X) : ShearSpread Q e f o o x s ↔ ShearSpread Q e f o o e s := by
  obtain ⟨_,inc⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  have eq {y} (n : Normal Q y) := (normal_spread p a c o y s).trans
    (base_spread p a (normal_form p a n inc))
  exact (eq u).trans (eq (normal_axes p a).1).symm

theorem normal_step (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (u : Normal Q x) (v : Normal Q y) (r : Same Q x o y) (s : X) :
    ShearSpread Q e f o x y s ↔ ShearSpread Q e f o e f s := by
  obtain ⟨_,inc⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨_,sq⟩ := p.product inc.1 inc.1
  have eq {l k} (nl : Normal Q l) (nk : Normal Q k) (g : Projective.pairing Q e l k o) :=
    (normal_spread p a c l k s).trans (zero_spread p a g
      (normal_form p a nl inc) (normal_form p a nk inc) sq)
  have yx := silent_pair p (x:=y) (y:=x) (fun t rt hit => p.origin t ((r t rt).mpr hit))
  obtain ⟨ne,nf,_⟩ := normal_axes p a
  exact (eq u v (square_zero_flip p yx)).trans (eq ne nf (right_axes p).1).symm

#print axioms normal_axes
#print axioms normal_form
#print axioms normal_spread
#print axioms normal_start
#print axioms normal_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
