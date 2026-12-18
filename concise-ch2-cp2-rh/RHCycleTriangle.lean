import RHCycleScale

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
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

variable {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : X × X}

theorem cycle_pair (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    (∃ x y, CycleEdge Q e o sign A₁ A₂ x ∧ CycleEdge Q e o sign A₂ A₁ y ∧ am_mul Q e o x y t) ↔
      GramCross Q e o sign A₁ A₂ A₂ A₁ t ∧ ¬ SameRow Q t o := by
  have forward {x y t : X} (h : CycleEdge Q e o sign A₁ A₂ x)
      (g : CycleEdge Q e o sign A₂ A₁ y) (xy : am_mul Q e o x y t) :
      GramCross Q e o sign A₁ A₂ A₂ A₁ t := by
    have ry := (cycle_edge_live w g).1
    obtain ⟨d,a,aa,ab,nd,_,xd⟩ := h
    obtain ⟨c,b,bb,ba,nc,_,yc⟩ := g
    obtain ⟨l,dc,_⟩ := am_total w (hs_axis w aa) c
    obtain ⟨s,tl,_⟩ := am_total w (am_closed w xy ry) l
    exact ⟨a,b,d,c,ab,ba,aa,bb,s,l,aq_quad w xy dc xd yc tl,dc,aq_live w dc nd nc,tl⟩
  constructor
  · rintro ⟨_,_,h,g,xy⟩
    exact ⟨forward h g xy,aq_live w xy (cycle_edge_live w h).2 (cycle_edge_live w g).2⟩
  rintro ⟨h,nt⟩
  have hh := h
  obtain ⟨_,_,_,_,ab,ba,aa,bb,_,_,uv,dc,nl,tl⟩ := hh
  have ns := aq_live w tl nt nl
  obtain ⟨x,hx⟩ := cycle_edge_exists w aa ab
    (fun z => nl ((am_zero w dc).mpr (.inl z))) (fun z => ns ((am_zero w uv).mpr (.inl z)))
  obtain ⟨y,hy⟩ := cycle_edge_exists w bb ba
    (fun z => nl ((am_zero w dc).mpr (.inr z))) (fun z => ns ((am_zero w uv).mpr (.inr z)))
  obtain ⟨r,xy,_⟩ := am_total w (cycle_edge_live w hx).1 y
  have eq := gram_unique w pin (forward hx hy xy) h
  cases eq
  exact ⟨x,y,hx,hy,xy⟩

def CycleTriangle (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C : X × X) (t : X) :=
  ∃ x y z l, CycleEdge Q e o sign A B x ∧ CycleEdge Q e o sign B C y ∧
    CycleEdge Q e o sign C A z ∧ am_mul Q e o x y l ∧ am_mul Q e o l z t

theorem triangle_word :
    EdgeWord Q e o α α (SnocEdge Q e o (SnocEdge Q e o (fun U => U α β) β γ) γ α) :=
  word_snoc (word_snoc word_edge)

theorem triangle_cycle :
    CycleProduct Q e o sign A (SnocEdge Q e o (SnocEdge Q e o (fun U => U α β) β γ) γ α) t ↔
      CycleTriangle Q e o sign (A α) (A β) (A γ) t := by
  constructor
  · rintro ⟨l,z,⟨x,y,ab,bc,xy⟩,ca,lz⟩
    exact ⟨x,y,z,l,ab,bc,ca,xy,lz⟩
  rintro ⟨x,y,z,l,ab,bc,ca,xy,lz⟩
  exact ⟨l,z,⟨x,y,ab,bc,xy⟩,ca,lz⟩

/-- Multiply the three mixed entries and the three diagonal entries
    separately. This is the normalized triangle invariant on its live locus. -/
theorem triangle_ratio (w : rw_marked Q e o f M D P)
    (h : CycleTriangle Q e o sign A₁ A₂ A₃ t) :
    ∃ a b c i j k u v, hs_form Q e o sign A₁ A₂ a ∧ hs_form Q e o sign A₂ A₃ b ∧
      hs_form Q e o sign A₃ A₁ c ∧ hs_form Q e o sign A₁ A₁ i ∧ hs_form Q e o sign A₂ A₂ j ∧
      hs_form Q e o sign A₃ A₃ k ∧ am_mul Q e o a b u ∧ am_mul Q e o i j v ∧
      CrossFraction Q e o u c v k t ∧ ¬ SameRow Q t o := by
  obtain ⟨x,y,z,l,hx,hy,hz,xy,lz⟩ := h
  have nl := aq_live w xy (cycle_edge_live w hx).2 (cycle_edge_live w hy).2
  have nt := aq_live w lz nl (cycle_edge_live w hz).2
  have rl := am_closed w xy (cycle_edge_live w hy).1
  have rt := am_closed w lz (cycle_edge_live w hz).1
  obtain ⟨i,a,aa,ab,ni,_,xi⟩ := hx
  obtain ⟨j,b,bb,bc,nj,_,yj⟩ := hy
  obtain ⟨k,c,cc,ca,nk,_,zk⟩ := hz
  obtain ⟨v,ij,_⟩ := am_total w (hs_axis w aa) j
  obtain ⟨u,lv,_⟩ := am_total w rl v
  obtain ⟨d,vk,_⟩ := am_total w (am_closed w ij (hs_axis w bb)) k
  obtain ⟨s,td,_⟩ := am_total w rt d
  exact ⟨a,b,c,i,j,k,u,v,ab,bc,ca,aa,bb,cc,aq_quad w xy ij xi yj lv,ij,
    ⟨s,d,aq_quad w lz vk lv zk td,vk,aq_live w vk (aq_live w ij ni nj) nk,td⟩,nt⟩

theorem triangle_reverse (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : hs_reversal Q e o sign R) (related : ∀ i, R (A i) (B i)) (xy : am_star Q e o x y) :
    CycleTriangle Q e o sign (A α) (A β) (A γ) x ↔ CycleTriangle Q e o sign (B α) (B β) (B γ) y :=
  triangle_cycle.symm.trans ((cycle_reverse w pin triangle_word law related xy).trans triangle_cycle)

#print axioms cycle_pair
#print axioms CycleTriangle
#print axioms triangle_word
#print axioms triangle_cycle
#print axioms triangle_ratio
#print axioms triangle_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
