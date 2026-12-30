import HKWord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {x' y' a' b' t' : X}

/-- One discrepancy read from the adjoint column. Neither this graph
    nor either of its boundary values contains a displacement. -/
def HKCell (Q : X → X → Prop) (e o p x y : X) (φ ρ : X → X) : Prop :=
  SameRow Q (φ e) x ∧
    ∃ r u, am_star Q e o p r ∧ am_mul Q e o r x u ∧ IntrinsicSum Q u (ρ e) y

def HKOne (Q : X → X → Prop) (e o : X) : ((X → X → Prop) → X → Prop) :=
  SumNext Q (fun _ t => t = o) e

theorem hk_cell_head (w : rw_marked Q e o f M D P) : HKHead Q e (HKCell Q e o p) := by
  rintro x y φ ρ ⟨row,r,u,pr,rx,add⟩
  exact ⟨row,fun _ yz => ⟨row,r,u,pr,rx,(ag_rows w am_refl am_refl yz).mp add⟩⟩

theorem hk_pair_move (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (ab : GraphPair Q e o K L d a x b y t)
    (aa : SameRow Q a a') (xx : SameRow Q x x')
    (bb : SameRow Q b b') (yy : SameRow Q y y') (tt : SameRow Q t t') :
    GraphPair Q e o K L d a' x' b' y' t' := by
  obtain ⟨u,read,_⟩ := ap_total w a b
  obtain ⟨m,base,_⟩ := ap_total w x y
  obtain ⟨n,zm,_⟩ := am_total w (am_closed w dd (ad_axis w dd)) m
  have add := (graph_pair_iff w k' l' dd read base zm).mp ab
  exact (graph_pair_iff w k' l' dd (ap_compat w read aa bb am_refl)
    (ap_compat w base xx yy am_refl) zm).mpr ((ag_rows w am_refl am_refl tt).mp add)

/-- The old weak edge reads exactly the graph tested against all
    admissible comparison columns. Neither argument needs a chosen name. -/
theorem hk_cell_rep (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) {φ ρ : X → X} (trial : HKCell Q e o p x y φ ρ) :
    HKRep Q e o K L d (HKOne Q e o) (HKCell Q e o p) φ ρ (WeakEdge Q e o K L d p x y) := by
  obtain ⟨row,r,u,pr,rx,ua⟩ := trial
  intro ξ η t
  constructor
  · rintro ⟨s,h,v,a,b,ps,sx,sv,ha,vb,pair⟩
    have hu := am_congr w sx rx (am_star_congr w ps pr am_refl) am_refl
    have ar := (an_group w).cancel ((ag_rows w hu am_refl am_refl).mp ha) ua am_refl
    exact ⟨fun _ => ξ,fun _ => b,⟨am_refl,s,v,ps,sv,vb⟩,o,t,rfl,
      hk_pair_move w k' l' dd pair ar (am_rev row) am_refl am_refl am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).1⟩
  rintro ⟨ψ,σ,⟨test,s,v,ps,sv,vb⟩,l,m,lo,pair,add⟩
  change l = o at lo
  cases lo
  have mt := (rc_add_zero w am_refl).mp (an_swap w add)
  exact ⟨s,u,v,ρ e,σ e,ps,am_move w rx (am_star_congr w pr ps am_refl) am_refl am_refl,sv,ua,vb,
    hk_pair_move w k' l' dd pair am_refl row am_refl test mt⟩

theorem hk_cell_fit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (rp : Aligned Q e p) :
    HKFit Q e o K L d (fun j => False ∨ j = e) (HKOne Q e o)
      (HKCell Q e o p) (fun x y C => C = WeakEdge Q e o K L d p x y) := by
  refine ⟨fun _ _ _ _ cell _ => ⟨_,rfl,hk_cell_rep w k' l' dd cell⟩,?_⟩
  rintro x y _ ax rfl
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨u,rx,_⟩ := am_total w rr x
  obtain ⟨a,ua⟩ := (an_group w).reversible.onto u y
  have cell : HKCell Q e o p x y (fun _ => x) (fun _ => a) := ⟨am_refl,r,u,pr,rx,ua⟩
  exact ⟨_,_,cell,fun _ _ => ax,hk_cell_rep w k' l' dd cell⟩

#print axioms HKCell
#print axioms HKOne
#print axioms hk_cell_head
#print axioms hk_pair_move
#print axioms hk_cell_rep
#print axioms hk_cell_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
