import NativeCompleteBook

/-! Reflection along one component preserves every ordered pairing. The
fixed point gives a silent direction when its row is nonempty. -/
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
variable {D : X → X → Prop}

theorem full_reversal (p : Spine Q e f o) (y : X) :
    ∃ D z, ProbeSymmetry Q D ∧ D y z ∧ HalfTurn Q y z := by
  have h := negate_bridge p
  obtain ⟨_,s⟩ := h.left y
  exact ⟨fun u v => IntrinsicSum Q u v o,_,(probe_symmetry_iff p).mpr
    ⟨h.left,h.right,fun l r => negate_pairing p l r⟩,s,(half_iff p _ _).mpr s⟩

theorem reversal_zero (p : Spine Q e f o) (d : ProbeSymmetry Q D)
    (xx : D x x) (yz : D y z) (neg : HalfTurn Q y z) : Projective.pairing Q e y x o := by
  obtain ⟨_,_,g,_⟩ := pair_value p y x
  have k := (probe_pair p (d.2.2 yz xx) _).mp g
  exact p.pin (p.double_zero ⟨o,p.origin,turn_pair p neg g k⟩) ▸ g

theorem reversal_silent (p : Spine Q e f o) (nx : ¬ Origin Q x) (d : ProbeSymmetry Q D)
    (xx : D x x) (yz : D y z) (neg : HalfTurn Q y z) : Same Q x o y :=
  axes_probe p nx (origin_pair p x) (reversal_zero p d xx yz neg)

/- Decompose into a part on the chosen direction and a remainder
perpendicular to it. Reverse the first part and keep the remainder. -/
def SplitReflection (Q : X → X → Prop) (e o y x z : X) :=
  ∃ u v w, IntrinsicSum Q u v o ∧ Projective.pairing Q e w y o ∧
    (∀ k, Projective.pairing Q e k y o → Projective.pairing Q e u k o) ∧
    IntrinsicSum Q u w x ∧ IntrinsicSum Q v w z

theorem reversal_cross (p : Spine Q e f o) (neg : IntrinsicSum Q u v o)
    (g : Projective.pairing Q e u k o) : Projective.pairing Q e v k o := by
  obtain ⟨_,rv,h,_⟩ := pair_value p v k
  have l := (Seed.moves p.incidence p.moves).commute p.origin
    ((Seed.moves p.incidence p.moves).plus_zero rv p.origin)
  exact pair_unique p (add_first p neg g h l) (origin_pair p k) ▸ h

theorem reflection_total (p : Spine Q e f o) (ny : ¬ Origin Q y) (x : X) :
    ∃ z, SplitReflection Q e o y x z := by
  obtain ⟨_,rn,n,_⟩ := pair_value p y y
  obtain ⟨_,ra,h,_⟩ := pair_value p x y
  obtain ⟨_,rt,mul,_⟩ := p.divide_right rn (fun z => ny (diagonal_null p (p.pin z ▸ n))) ra
  obtain ⟨u,sc⟩ := scale_full p rt y
  obtain ⟨w,s⟩ := (sum_laws p).reversible.onto u x
  obtain ⟨v,t⟩ := (negate_bridge p).left u
  obtain ⟨z,r⟩ := sum_full p v w
  refine ⟨z,u,v,w,t,?_,fun _ k => scale_pairing_left p sc (square_zero_flip p k)
    (p.times_zero_right rt),s,r⟩
  obtain ⟨_,rb,b,_⟩ := pair_value p w y
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,l⟩ := ops.sum_exists p.origin ra rb
  have eq := pair_unique p (add_first p s (scale_pairing_left p sc n mul) b l) h
  exact ops.cancel p.origin (eq ▸ l) (ops.plus_zero ra p.origin) ▸ b

theorem reflection_probes (p : Spine Q e f o) (ny : ¬ Origin Q y) :
    ProbeSymmetry Q (SplitReflection Q e o y) := by
  refine ⟨reflection_total p ny,?_,?_⟩
  · intro x
    obtain ⟨_,_,_,_,neg,h,c,l,r⟩ := reflection_total p ny x
    exact ⟨_,_,_,_,negate_reverse p neg,h,fun k g => reversal_cross p neg (c k g),r,l⟩
  rintro _ _ _ _ ⟨u,v,w,a,r,c,l,l'⟩ ⟨i,j,k,b,s,d,m,m'⟩
  obtain ⟨_,ru,g,_⟩ := pair_value p u i
  obtain ⟨_,rw,h,_⟩ := pair_value p w k
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin ru rw
  have up := ops.plus_zero ru p.origin
  have down := ops.commute p.origin (ops.plus_zero rw p.origin)
  have first := add_first p l (add_second p m g (c _ s) up)
    (add_second p m (square_zero_flip p (d _ r)) h down) sum
  have last := add_first p l' (add_second p m' ((negate_pairing p a b _).mp g)
    (reversal_cross p a (c _ s)) up)
    (add_second p m' (square_zero_flip p (reversal_cross p b (d _ r))) h down) sum
  exact (probe_equal p first last).mpr rfl

theorem silent_reversal_live (p : Spine Q e f o) (ny : ¬ Origin Q y) (r : Same Q x o y) :
    ∃ D z, ProbeSymmetry Q D ∧ D x x ∧ D y z ∧ HalfTurn Q y z := by
  have zero := (sum_laws p).reversible.zero p.origin
  obtain ⟨z,n⟩ := (negate_bridge p).left y
  have g := silent_pair p (x:=y) (y:=x) (fun k r' h => p.origin k ((r k r').mpr h))
  exact ⟨_,z,reflection_probes p ny,
    ⟨o,o,x,(zero o).1,square_zero_flip p g,fun k _ => origin_pair p k,(zero x).1,(zero x).1⟩,
    ⟨y,z,o,n,origin_pair p y,fun _ h => square_zero_flip p h,(zero y).2,(zero z).2⟩,
    (half_iff p _ _).mpr n⟩

theorem silent_reversal (p : Spine Q e f o) (_a : Anchor Q e) (_nx : Normal Q x)
    (ny : Normal Q y) (r : Same Q x o y) :
    ∃ D z, ProbeSymmetry Q D ∧ D x x ∧ D y z ∧ HalfTurn Q y z :=
  silent_reversal_live p (normal_live p ny) r

#print axioms full_reversal
#print axioms reversal_zero
#print axioms reversal_silent
#print axioms SplitReflection
#print axioms reversal_cross
#print axioms reflection_total
#print axioms reflection_probes
#print axioms silent_reversal_live
#print axioms silent_reversal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
