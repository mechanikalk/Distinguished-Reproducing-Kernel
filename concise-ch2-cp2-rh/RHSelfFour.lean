import RHSelfProjection
import RHLocalFourWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


open Double
open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)

/-- Four coordinates admit projection onto any direction. On a blank
    direction the original point itself represents the reading. -/
theorem self_four_project (k x : Vec Complex) :
    ∃ a, Contact.A rel k a ∧ Contact.Agree rel k x a := by
  rcases Fld.dec (h4 k k) 𝟘 with z|live
  · exact ⟨x,.inr (fun ⟨t,kt,_⟩ => origin.mpr (h4_definite z) t kt),fun _ _ => Iff.rfl⟩
  have nk : k ≠ zero4 := fun p => live ((congrArg (fun u => h4 u k) p).trans (h4_zero k))
  let b := h4 x k * Fld.inv (h4 k k)
  refine ⟨scale b k,(Double.axis nk).mpr ⟨b,rfl⟩,(agreement nk).mpr ?_⟩
  rw [h4_scale]
  exact ((mulA _ _ _).trans ((congrArg (fun c => h4 x k * c)
    ((mulC _ _).trans (mulI live))).trans (mul1 _))).symm

/-- Exactly the same reconstruction of (4) from (5) works in four
    coordinates, including a positive witness outside the direction. -/
theorem self_four_back (k x : Vec Complex) :
    (Contact.A rel k x ↔ CalAxis (Contact.Agree rel) k x) ∧
    (¬ CalAxis (Contact.Agree rel) k x → ∃ t, rel k t ∧ rel x t) := by
  have full (u : Vec Complex) (z : u = zero4) : CalFull (Contact.Agree rel) u :=
    fun a b h => (Contact.whole rel a b).mp
      (fun t => h t (.inr fun ⟨v,uv,_⟩ => origin.mpr z v uv))
  rcases Fld.dec (h4 x x) 𝟘 with z|live
  · have fx := full x (h4_definite z)
    exact ⟨⟨fun _ => .inl fx,fun _ => .inr fun ⟨t,_,xt⟩ => origin.mpr (h4_definite z) _ xt⟩,
      fun no => (no (.inl fx)).elim⟩
  have nx : x ≠ zero4 := fun p => live ((congrArg (fun u => h4 u x) p).trans (h4_zero x))
  rcases Fld.dec (h4 k k) 𝟘 with z|liveK
  · have fk := full k (h4_definite z)
    have inc : CalAxis (Contact.Agree rel) k x := .inr fun a b h => fk a b h x
    exact ⟨⟨fun _ => inc,fun _ => .inr fun ⟨t,kt,_⟩ => origin.mpr (h4_definite z) _ kt⟩,
      fun no => (no inc).elim⟩
  have nk : k ≠ zero4 := fun p => liveK ((congrArg (fun u => h4 u k) p).trans (h4_zero k))
  have forward (line : Contact.A rel k x) : CalAxis (Contact.Agree rel) k x := by
    obtain ⟨b,eq⟩ := (Double.axis nk).mp line
    right
    intro u v same
    apply (agreement nx).mpr
    rw [eq,h4_scale_right,h4_scale_right,(agreement nk).mp same]
  refine ⟨⟨forward,?_⟩,fun no => (projection_or_common nk x).resolve_left
    (fun h => no (forward ((Double.axis nk).mpr h)))⟩
  rintro (fx|inc)
  · exact (no_pair_separates x x (fun z => nx (origin.mp z)) (fun z => nx (origin.mp z))
      (fun a b h _ => (Contact.whole rel a b).mpr (fx a b h))).elim
  obtain ⟨a,ka,eq⟩ := self_four_project k x
  have atX := (agreement nx).mp (inc x a eq)
  have atA : h4 x a = h4 a a := by
    obtain ⟨c,r⟩ := (Double.axis nk).mp ka
    have aux (t : Vec Complex) (h : t = scale c k) : h4 x t = h4 a t := by
      rw [h,h4_scale_right,h4_scale_right,(agreement nk).mp eq]
    exact aux a r
  have xa : x = a := equal_of_difference (by
    rw [h4_add_right,h4_add_right,h4_scale_right,h4_scale_right,atX,atA])
  exact xa.symm ▸ ka

/-- All other tests pass, yet no choice of the perpendicular motion
    or of its incoming mark can make the local comparisons consistent. -/
theorem self_four_boundary :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∃ R f, hs_perp_motion Q R ∧ R f e) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    ¬ (∃ R f, hs_perp_motion Q R ∧ R f e ∧
      ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  have read := self_return_iff.mpr ⟨Double.symmetric,Double.loop,Double.exact_return Split.squares⟩
  have hit := fun k x => (self_four_back k x).2
  have eq := self_contact_iff.mpr (fun x k _ => self_four_project k x)
  have point := self_identify Double.symmetric eq
  obtain ⟨i,sq⟩ := Split.squares (-𝟙)
  exact ⟨read,fun k x => (self_four_back k x).1,hit,eq,point,
    ⟨_,_,Double.rotation,Double.across⟩,cycle sq (skew_root sq),
    fun t => no_frame _ (self_recover ⟨read,point,hit,t⟩)⟩

/-- The failure already occurs at the blank. The same input allows
    e and e plus the third basis vector. The latter itself separates
    the reports using a test that contacts e. -/
theorem self_four_conflict :
    let Q := Double.rel (F := Complex)
    let e := e4 (F := Complex)
    let z : Vec Complex := (pe,pe)
    LocalStep Q e f4 zero4 e ∧ LocalStep Q e f4 zero4 z ∧
    Q z e ∧ ¬ Contact.Agree Q z e z := by
  let z : Vec Complex := (pe,pe)
  have ze : Double.rel z e4 := by unfold Double.rel z; fring [h4,h,e4,pe,po]
  have zz : h4 z z = 𝟙 + 𝟙 := by unfold z; fring [h4,h,pe]
  obtain ⟨a,b,_⟩ := two_outputs (F:=Complex)
  refine ⟨⟨_,corner.1,corner.2,a⟩,⟨_,corner.1,corner.2,b⟩,ze,?_⟩
  intro same
  have bad : h4 z z = 𝟙 := (same z (.inl (fun _ => Iff.rfl))).mp (Double.symmetric _ _ ze)
  exact Fld.one_ne_zero (ClaudeModel.add_right_cancel
    (zz.symm.trans (bad.trans (zero_add _).symm)))

#print axioms self_four_project
#print axioms self_four_back
#print axioms self_four_boundary
#print axioms self_four_conflict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
