import BXdReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- The original line test, using only the signed pairs read in the box. -/
def BZkOn (Q : X → X → Prop) (e o r : X) (H : X → X → Prop) (m b x : X) : Prop :=
  ∃ y a, BCeIn Q e o r x y ∧ H x y ∧ am_mul Q e o m x a ∧ IntrinsicSum Q a b y

/-- Start from the observed seeds. Apply row agreement and the original
    third intersection, including the sum which tests multiplicity.
    The slope and intercept use the same box as the three pairs. -/
def BZkRead (Q : X → X → Prop) (e o r : X) (C : X → Prop) (H : X → X → Prop)
    (z : X) : Prop :=
  ∀ S : X → Prop,
    (∀ x y, C x → BCeIn Q e o r x y → H x y → S x) →
    (∀ x y, S x → SameRow Q x y → S y) →
    (∀ x y t m b u v, S x → S y → BCeIn Q e o r m b →
      BZkOn Q e o r H m b x → BZkOn Q e o r H m b y → BZkOn Q e o r H m b t →
      IntrinsicSum Q x y u → IntrinsicSum Q u t v → am_mul Q e o m m v → S t) → S z

theorem bzk_extend (w : rw_marked Q e o f M D P)
    (rs : Within Q e o r s) (sub : ∀ x y, BCeIn Q e o r x y → H x y → I x y)
    (read : BZkRead Q e o r C H z) : BZkRead Q e o s C I z := by
  have extend : ∀ a b x, BZkOn Q e o r H a b x → BZkOn Q e o s I a b x := by
    rintro a b x ⟨y,t,xy,hit,prod,sum⟩
    exact ⟨y,t,bce_extend w rs xy,sub x y xy hit,prod,sum⟩
  intro S base move line
  exact read S (fun x y seed xy hit => base x y seed (bce_extend w rs xy) (sub x y xy hit))
    move (fun x y t m b u v sx sy mb a c d =>
      line x y t m b u v sx sy (bce_extend w rs mb) (extend m b x a) (extend m b y c)
        (extend m b t d))

/-- A positive result requires an actual observed seed. -/
theorem bzk_seed (read : BZkRead Q e o r C H z) :
    ∃ x y, C x ∧ BCeIn Q e o r x y ∧ H x y :=
  read (fun _ => ∃ x y, C x ∧ BCeIn Q e o r x y ∧ H x y)
    (fun x y seed xy hit => ⟨x,y,seed,xy,hit⟩)
    (fun _ _ old _ => old) (fun _ _ _ _ _ _ _ old _ _ _ _ _ _ _ _ => old)

theorem bzk_sound (w : rw_marked Q e o f M D P)
    (pts : ∀ x y, BCeIn Q e o r x y → H x y → BUPoint Q e o A B x y)
    (read : BZkRead Q e o r C H z)
    (closed : BUClosed Q e o A B H') (inc : ∀ x, C x → BULive Q e o A B x → H' x) :
    H' z := by
  have onLine : ∀ a b x, BZkOn Q e o r H a b x → BUOn Q e o A B a b x := by
    rintro a b x ⟨y,t,xy,hit,prod,sum⟩
    exact ⟨y,t,pts x y xy hit,prod,sum⟩
  refine read H' (fun x y seed xy hit => inc x seed ⟨y,pts x y xy hit⟩) closed.2.1 ?_
  rintro x y t m b u v sx sy ⟨d,a,c,hd,nd,_,dm,db,ha,hc⟩ ax ay at' xy ut mm
  exact closed.2.2 x y t sx sy ⟨m,b,u,v,⟨d,a,hd,nd,be_integer w ha,dm⟩,
    ⟨d,c,hd,nd,be_integer w hc,db⟩,onLine m b x ax,onLine m b y ay,
    onLine m b t at',xy,ut,mm⟩

#print axioms BZkOn
#print axioms BZkRead
#print axioms bzk_extend
#print axioms bzk_seed
#print axioms bzk_sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
