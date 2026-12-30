import BYeColumn
import BDrDrop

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Two different high columns are obtained within the same free step.
    The second one cannot recover the first over the original family. -/
theorem bye_pins (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B z)
    (free : BUFree Q e o A B C z) :
    ∃ x u, BUSpan Q e o A B C z x ∧ ¬ C x ∧ BUSpan Q e o A B C x u ∧ ¬ C u ∧
      ¬ BUSpan Q e o A B C u x ∧ BVOutside Q e o (fun p =>
        ∀ m, am_mul Q e o p p m → ∃ t s,
          BYeColumn Q e o A B p m x t ∧ BYeColumn Q e o A B p m u s ∧
          BGdPins Q e o f K L A B p t s) := by
  obtain ⟨x,y,xy,ny,zx,nx,_⟩ := bdr_drop w closed pt free
  obtain ⟨u,v,uv,nv,xu,nu,ux⟩ := bdr_drop w closed ⟨y,xy⟩ (bu_replace free zx nx)
  have ne := bdr_distinct w closed ⟨v,uv⟩ ux
  have both := bv_join w (bye_column w hA hB xy ny) (bye_column w hA hB uv nv)
  have ranges := bv_join w (bgd_range w hA) (bgd_range w hB)
  refine ⟨x,u,zx,nx,xu,nu,ux,bv_map (bv_join w ranges
    (bv_join w (bv_separate w xy.1 uv.1 ne) both)) ?_⟩
  rintro p hp ⟨⟨ar,br⟩,sep,first,last⟩ m pp
  obtain ⟨t,atT⟩ := first m pp
  obtain ⟨s,atS⟩ := last m pp
  obtain ⟨_,_,a,b,left,ap,_,xa,_⟩ := atT.2.1
  obtain ⟨_,_,c,d,right,cp,_,uc,_⟩ := atS.2.1
  have diff : ¬ SameRow Q a c := fun ac => sep c (bv_at_move w xa am_refl ac) uc
  obtain ⟨ht,nt,tm,hit⟩ := atT.2.2
  obtain ⟨hs,ns,sm,also⟩ := atS.2.2
  refine ⟨t,s,atT,atS,ar,br,⟨m,a,b,c,d,pp,left,right,diff,⟨ht,nt,tm,
    (bb_hit w kc lc).mpr hit⟩,hs,ns,sm,(bb_hit w kc lc).mpr also⟩,?_⟩
  intro E J er jr l r
  obtain ⟨ae,bj⟩ := bgd_pair w hA hB (bgd_whole w er) (bgd_whole w jr) hp
    left right ap cp hit also diff ((bb_hit w kc lc).mp l) ((bb_hit w kc lc).mp r)
  exact ⟨bgd_equal w hp ar er ae,bgd_equal w hp br jr bj⟩

#print axioms bye_pins
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
