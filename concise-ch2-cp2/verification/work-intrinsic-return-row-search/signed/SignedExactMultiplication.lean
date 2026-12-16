import SignedExactExchangeProof

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- The exact order test on two names already gives the product.
    For this implication, a single placement per live target suffices.
    The existence of repeated placements and the action on triples
    play no role. The inverse reverses the relation on the whole state. -/
theorem hs_exact_action_algebra (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (off : ¬ ∀ x, Aligned Q e x)
    (access : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (swap : ∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
      H x u → A u y → A x v → H v z → z=y) :
    (∀ a b, Aligned Q e a → Aligned Q e b →
      ∃ c, Aligned Q e c ∧ (∀ z, am_mul Q e o a b z ↔ z=c) ∧
        (∀ z, am_mul Q e o b a z ↔ z=c) ∧ (c=o ↔ a=o ∨ b=o)) ∧
    (∀ a, Aligned Q e a → ∀ z, (am_mul Q e o e a z ↔ z=a) ∧ (am_mul Q e o a e z ↔ z=a)) ∧
    (∀ a b x c y u v, Aligned Q e a → Aligned Q e b → Aligned Q e x →
      am_mul Q e o a b c → am_mul Q e o b x y →
        am_mul Q e o c x u → am_mul Q e o a y v → u=v) ∧
    ∀ a, Aligned Q e a → a ≠ o → ∃ b, Aligned Q e b ∧ b ≠ o ∧
      (∀ t, am_mul Q e o a t e ↔ t=b) ∧ (∀ t, am_mul Q e o t a e ↔ t=b) ∧
      ∀ x y, am_mul Q e o a x y ↔ am_mul Q e o b y x := by
  have reflect {H J : X → X → Prop} (h : pmv_pair Q H J) :=
    rw_motion_reflect sym access off h
  have ne : ¬ Origin Q e := fun h => off (hs_col_blank h)
  have eo : e ≠ o := fun h => ne (h.symm ▸ zero)
  have ao := total_aligned_flip (hs_col_blank zero e)
  have single {H J : X → X → Prop} {x y z : X} (h : pmv_pair Q H J)
      (start : x=e ∨ x=o) (xy : H x y) (xz : H x z) : z=y :=
    swap _ _ _ _ h (hs_exact_id Q) x y y x z start xy rfl rfl xz
  obtain ⟨T,q,sat⟩ := ge_saturate (sc_refl Q)
  have blank {x : X} (xo : SameRow Q x o) : x=o :=
    single (pmv_of q) (.inr rfl) (sat o o o rfl am_refl) (sat o o x rfl (am_rev xo))
  have act {a : X} (ea : Aligned Q e a) (na : a ≠ o) :
      ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨H,J,h,ha⟩ := (access ea).resolve_left (fun r => na (blank (am_rev r)))
    exact ⟨H,J,reflect h,ha⟩
  have reach {a b : X} (ea : Aligned Q e a) (eb : Aligned Q e b) :
      ∃ c, Aligned Q e c ∧ am_mul Q e o a b c := by
    rcases access ea with za|⟨H,J,h,ha⟩
    · exact ⟨o,ao,.inl ⟨am_rev za,am_refl⟩⟩
    obtain ⟨c,bc⟩ := h.1.1 b
    exact ⟨c,(h.1.2.2 bc e).mp eb,.inr ⟨H,J,h,ha,bc⟩⟩
  have vanishes {a b c : X} (m : am_mul Q e o a b c) : c=o ↔ a=o ∨ b=o := by
    rcases m with ⟨a0,c0⟩|⟨H,J,h,ha,bc⟩
    · exact ⟨fun _ => .inl (blank a0),fun _ => blank c0⟩
    have atZero := sc_origin (reflect h) bc
    refine ⟨fun co => .inr (blank (hs_shift_blank (atZero.mpr (co.symm ▸ zero)) zero)),?_⟩
    rintro (za|zb)
    · exact (ne ((sc_origin (reflect h) ha).mpr (za.symm ▸ zero))).elim
    exact blank (hs_shift_blank (atZero.mp (zb.symm ▸ zero)) zero)
  have cross {a b c d : X} (m : am_mul Q e o a b c) (n : am_mul Q e o b a d) : d=c := by
    rcases m with ⟨a0,c0⟩|⟨H,J,h,ha,bc⟩
    · exact ((vanishes n).mpr (.inr (blank a0))).trans (blank c0).symm
    rcases n with ⟨b0,d0⟩|⟨A,B,p,pb,ad⟩
    · have m' : am_mul Q e o a b c := .inr ⟨H,J,h,ha,bc⟩
      exact (blank d0).trans ((vanishes m').mpr (.inr (blank b0))).symm
    exact swap _ _ _ _ p h e b c a d (.inl rfl) pb bc ha ad
  have unique {a b c d : X} (ea : Aligned Q e a) (eb : Aligned Q e b)
      (m : am_mul Q e o a b c) (n : am_mul Q e o a b d) : c=d := by
    obtain ⟨_,_,k⟩ := reach eb ea
    exact (cross k m).trans (cross k n).symm
  have left {a c : X} (ea : Aligned Q e a) (m : am_mul Q e o e a c) : c=a :=
    unique am_unit ea m am_one_left
  refine ⟨?_,?_,?_,?_⟩
  · intro a b ea eb
    obtain ⟨c,ec,m⟩ := reach ea eb
    obtain ⟨d,_,n⟩ := reach eb ea
    have eq := cross m n
    subst d
    refine ⟨c,ec,fun z => ⟨fun u => cross n u,?_⟩,fun z => ⟨fun u => cross m u,?_⟩,vanishes m⟩
    · rintro rfl
      exact m
    rintro rfl
    exact n
  · intro a ea z
    obtain ⟨u,_,p⟩ := reach ea am_unit
    have eq := cross am_one_left p
    subst u
    refine ⟨⟨left ea,?_⟩,⟨fun h => cross am_one_left h,?_⟩⟩
    · rintro rfl
      exact am_one_left
    rintro rfl
    exact p
  · intro a b x c y u v ea eb ex ab bx cx ay
    rcases ab with ⟨a0,c0⟩|⟨H,J,h,ha,bc⟩
    · exact ((vanishes cx).mpr (.inl (blank c0))).trans
        ((vanishes ay).mpr (.inl (blank a0))).symm
    rcases bx with ⟨b0,y0⟩|⟨A,B,p,pb,xy⟩
    · have ab' : am_mul Q e o a b c := .inr ⟨H,J,h,ha,bc⟩
      exact ((vanishes cx).mpr (.inl ((vanishes ab').mpr (.inr (blank b0))))).trans
        ((vanishes ay).mpr (.inr (blank y0))).symm
    obtain ⟨t,yt⟩ := h.1.1 y
    have ct : am_mul Q e o c x t := .inr ⟨_,_,pmv_join p h,⟨b,pb,bc⟩,⟨y,xy,yt⟩⟩
    exact (unique ((h.1.2.2 bc e).mp eb) ex cx ct).trans
      (unique ea ((p.1.2.2 xy e).mp ex) (.inr ⟨H,J,h,ha,yt⟩) ay)
  have opposite {a b : X} (p : am_mul Q e o a b e) : am_mul Q e o b a e := by
    rcases p with ⟨_,eq⟩|⟨H,J,h,ha,be⟩
    · exact (eo (blank eq)).elim
    exact am_of (rb_shift_back (reflect h)) be ha
  have right {a b t : X} (p : am_mul Q e o a b e) (r : am_mul Q e o t a e) : t=b := by
    rcases p with ⟨_,eq⟩|⟨H,J,h,ha,be⟩
    · exact (eo (blank eq)).elim
    rcases r with ⟨_,eq⟩|⟨A,B,m,mt,ae⟩
    · exact (eo (blank eq)).elim
    obtain ⟨y,ty⟩ := h.1.1 t
    have ye := swap _ _ _ _ h m e a e t y (.inl rfl) ha ae mt ty
    subst y
    exact single (pmv_of (rb_shift_back (reflect h))) (.inl rfl) be ty
  have undo {a b x y : X} (p : am_mul Q e o a b e) (m : am_mul Q e o a x y) :
      am_mul Q e o b y x := by
    rcases m with ⟨a0,_⟩|⟨H,J,h,ha,xy⟩
    · exact (eo ((vanishes p).mpr (.inl (blank a0)))).elim
    obtain ⟨t,te⟩ := h.1.2.1 e
    have inv := rb_shift_back (reflect h)
    have tb := right p (am_of inv te ha)
    subst t
    exact am_of inv te xy
  intro a ea na
  obtain ⟨H,J,h,ha⟩ := act ea na
  obtain ⟨b,be⟩ := h.1.2.1 e
  have ab := am_of (o := o) h ha be
  have ba := opposite ab
  refine ⟨b,(h.1.2.2 be e).mpr am_unit,fun eq => eo ((vanishes ab).mpr (.inr eq)),
    fun t => ⟨fun m => right ab (opposite m),?_⟩,fun t => ⟨fun m => right ab m,?_⟩,
    fun x y => ⟨undo ab,undo ba⟩⟩
  · rintro rfl
    exact ab
  rintro rfl
  exact ba

/-- Apply the action argument on the original direction, even before
    selecting a normalized unit for the pair of kernels. -/
theorem hs_exact_exchange_inverse (h : hs_exact_exchange Q e o) :
    ∀ a, Aligned Q e a → a ≠ o → ∃ b, Aligned Q e b ∧ b ≠ o ∧
      (∀ t, am_mul Q e o a t e ↔ t=b) ∧ (∀ t, am_mul Q e o t a e ↔ t=b) ∧
      ∀ x y, am_mul Q e o a x y ↔ am_mul Q e o b y x := by
  obtain ⟨sym,zero,_,⟨z,away⟩,_,root,swap,_⟩ := hs_exact_exchange_parts.mp h
  have access : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
    intro a ea
    rcases root a ea with blank|⟨H,J,u,p,eu,ua⟩
    · exact .inl (hs_shift_blank zero blank)
    exact .inr ⟨_,_,pmv_join p p,u,eu,ua⟩
  exact (hs_exact_action_algebra sym zero (fun all => away (all z)) access swap).2.2.2

#print axioms hs_exact_action_algebra
#print axioms hs_exact_exchange_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
