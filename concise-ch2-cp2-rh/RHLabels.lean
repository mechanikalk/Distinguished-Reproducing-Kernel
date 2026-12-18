import RHReenter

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

variable {K L : X → X → X → Prop} {H J : X → X → Prop}

/-- Each face determines a symmetric contact relation. -/
theorem label_symmetry (link : Equivalent Q (Links K)) : ∀ x y, Q x y → Q y x :=
  fun x y xy => (link y x).mpr (((link x y).mp xy).elim Or.inr Or.inl)

/-- An onto correspondence preserving literal output labels preserves
    the contact relation reconstructed from that face. -/
theorem label_bridge (link : Equivalent Q (Links K)) (move : Transport K D) :
    Bridge Q Q D := by
  refine ⟨move.1,move.2.1,?_⟩
  have edges : ∀ {x y u v}, D x u → D y v → (KernelEdges K x y ↔ KernelEdges K u v) := by
    intro x y u v xu yv
    constructor
    · rintro ⟨a,b,xy,row⟩
      exact ⟨a,b,(move.2.2 xu yv a).mp xy,row⟩
    rintro ⟨a,b,uv,row⟩
    exact ⟨a,b,(move.2.2 xu yv a).mpr uv,row⟩
  intro x y u v xu yv
  exact (link x y).trans ((or_congr (edges xu yv) (edges yv xu)).trans (link u v).symm)

/-- A scalar reading evaluates every paired motion at its image of the unit. -/
theorem probe_chain (sym : ∀ x y, Q x y → Q y x) (xy : ap_value Q e o x y a)
    (pair : pmv_pair Q H J) (et : H e t) : Chain H Q y x ↔ Q a t := by
  constructor
  · rintro ⟨z,yz,zx⟩
    exact (xy.2 (.inr ⟨H,J,pair,et,yz⟩)).mp (sym _ _ zx)
  intro at'
  obtain ⟨z,yz⟩ := pair.1.1 y
  exact ⟨z,yz,sym _ _ ((xy.2 (.inr ⟨H,J,pair,et,yz⟩)).mpr at')⟩

/-- Transport the two observations, including the doubled input.
    Decoding them gives equality for every paired contact test. -/
theorem labels_return (sym : ∀ x y, Q x y → Q y x) (h : ProbeLaws Q e o K L)
    (d : Bridge Q Q D) (first : KeepsLabels K D) (second : KeepsLabels L D)
    (xu : D x u) (yv : D y v) : ent_same Q x y u v := by
  obtain ⟨a,r,k,l,m,n,yx,yy,ky,ly,kr,lr,only⟩ := h y x
  obtain ⟨b,_,_,_,_,_,vu,_⟩ := h v u
  obtain ⟨s,rs⟩ := d.left r
  have eq := (only b).mp ⟨v,u,s,ir_carry_push_sum d yv yv rs yy,
    (first yv xu k).mp ky,(second yv xu l).mp ly,(first rs xu m).mp kr,(second rs xu n).mp lr,vu⟩
  subst b
  intro H J pair
  obtain ⟨t,et⟩ := pair.1.1 e
  exact (probe_chain sym yx pair et).trans (probe_chain sym vu pair et).symm

/-- Conversely the contact tests transport each scalar reading. -/
theorem return_value (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (yx : ap_value Q e o y x a) (vu : ap_value Q e o v u b)
    (same : ent_same Q x y u v) : ap_value Q e o v u a := by
  refine ⟨yx.1,?_⟩
  intro t r hit
  rcases hit with ⟨z,rz⟩|⟨H,J,pair,et,ur⟩
  · exact ⟨fun vr => (zero v ((rz v).mp (sym _ _ vr))).elim,
      fun at' => (zero a ((z a).mp (sym _ _ at'))).elim⟩
  exact (vu.2 (.inr ⟨H,J,pair,et,ur⟩)).trans (((probe_chain sym vu pair et).symm.trans
    (same H J pair).symm).trans (probe_chain sym yx pair et))

/-- The selected responses preserve their actual output names under
    every correspondence preserving all contact comparisons. -/
theorem return_labels (w : rw_marked Q e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (same : ∀ x y u v, H x u → H y v → ent_same Q x y u v) :
    KeepsLabels K H ∧ KeepsLabels L H := by
  have vals : ∀ {x y u v a}, H x u → H y v →
      (ap_value Q e o x y a ↔ ap_value Q e o u v a) := by
    intro x y u v a xu yv
    have eq := same _ _ _ _ yv xu
    obtain ⟨_,xy,_⟩ := ap_total w x y
    obtain ⟨_,uv,_⟩ := ap_total w u v
    exact ⟨fun p => return_value w.1 (ra_origin w) p uv eq,
      fun p => return_value w.1 (ra_origin w) p xy (fun A B g => (eq A B g).symm)⟩
  constructor
  · intro x y u v xu yv z
    apply (k x y z).trans
    refine Iff.trans ?_ (k u v z).symm
    constructor
    · rintro ⟨a,p,t⟩
      exact ⟨a,(vals xu yv).mp p,t⟩
    rintro ⟨a,p,t⟩
    exact ⟨a,(vals xu yv).mpr p,t⟩
  intro x y u v xu yv z
  apply (l x y z).trans
  refine Iff.trans ?_ (l u v z).symm
  constructor
  · rintro ⟨a,b,c,p,t⟩
    exact ⟨a,b,c,(vals xu yv).mp p,t⟩
  rintro ⟨a,b,c,p,t⟩
  exact ⟨a,b,c,(vals xu yv).mpr p,t⟩

#print axioms label_symmetry
#print axioms label_bridge
#print axioms probe_chain
#print axioms labels_return
#print axioms return_value
#print axioms return_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
