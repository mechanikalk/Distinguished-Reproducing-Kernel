import BViReturn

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

/-- Changing coefficient names keeps the original pair of rational rows. -/
theorem bgd_spans_point (w : rw_marked Q e o f M D P)
    (ae : SameRow Q A E) (bj : SameRow Q B J)
    (pt : BUPoint Q e o A B x y) : BUPoint Q e o E J x y := by
  obtain ⟨hx,hy,r,s,l,v,a,cube,Ax,rs,lB,yy,ao⟩ := pt
  exact ⟨hx,hy,r,s,l,v,a,cube,am_move w Ax ae am_refl am_refl,rs,
    (ag_rows w am_refl bj am_refl).mp lB,yy,ao⟩

/-- All three witnesses still use the same line and the original sum test. -/
theorem bgd_spans_closed (w : rw_marked Q e o f M D P)
    (ae : SameRow Q A E) (bj : SameRow Q B J)
    (closed : BUClosed Q e o A B C) : BUClosed Q e o E J C := by
  refine ⟨?_,closed.2.1,?_⟩
  · intro x cx
    obtain ⟨y,pt⟩ := closed.1 x cx
    exact ⟨y,bgd_spans_point w ae bj pt⟩
  rintro x y z cx cy ⟨m,b,s,t,hm,hb,lx,ly,lz,xy,sz,mm⟩
  have onLine : ∀ u, BUOn Q e o E J m b u → BUOn Q e o A B m b u := by
    rintro u ⟨v,r,pt,mu,rb⟩
    exact ⟨v,r,bgd_spans_point w (am_rev ae) (am_rev bj) pt,mu,rb⟩
  exact closed.2.2 x y z cx cy
    ⟨m,b,s,t,hm,hb,onLine x lx,onLine y ly,onLine z lz,xy,sz,mm⟩

theorem bgd_spans_same (w : rw_marked Q e o f M D P)
    (ae : SameRow Q A E) (bj : SameRow Q B J)
    (x y : X) : BUSpan Q e o A B C x y ↔ BUSpan Q e o E J C x y :=
  ⟨fun hit H closed => hit H (bgd_spans_closed w (am_rev ae) (am_rev bj) closed),
    fun hit H closed => hit H (bgd_spans_closed w ae bj closed)⟩

/-- Every adjoining is made at the same abscissa. Its strict failure
    of recovery is tested over the corresponding earlier family. -/
theorem bgd_spans (w : rw_marked Q e o f M D P)
    (ae : SameRow Q A E) (bj : SameRow Q B J) (ij : SameRow Q i j)
    (chain : BUChain Q e o A B i C) :
    ∃ H, BUChain Q e o E J j H ∧ ∀ x, C x ↔ H x := by
  refine (bu_index w chain ij) (fun k U => ∃ V, BUChain Q e o E J k V ∧
    ∀ t, U t ↔ V t) ?_ ?_
  · exact fun _ ko => ⟨_,bu_begin ko,fun _ => ⟨fun h => h,fun h => h⟩⟩
  rintro k l U x ⟨V,old,same⟩ kl ⟨y,pt⟩ free
  have span := bgd_spans_same (C := U) w ae bj
  have step : BUFree Q e o E J U x := by
    refine ⟨free.1,?_⟩
    intro a xa miss
    obtain ⟨z,az,out,no⟩ := free.2 a ((span x a).mpr xa) miss
    exact ⟨z,(span a z).mp az,out,fun za => no ((span z a).mpr za)⟩
  exact ⟨_,bu_more old kl ⟨y,bgd_spans_point w ae bj pt⟩ (bcu_free same step),
    fun t => (span x t).trans (bcu_sub same t)⟩

#print axioms bgd_spans_point
#print axioms bgd_spans_closed
#print axioms bgd_spans_same
#print axioms bgd_spans
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
