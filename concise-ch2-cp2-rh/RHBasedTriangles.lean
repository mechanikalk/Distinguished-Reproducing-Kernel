import RHCycleFan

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

/-- One triangle per directed edge. The product is the original
    closed value times an explicitly computed positive multiplier. -/
theorem based_triangles (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α F)
    (diag : ∀ i, ∃ d, hs_form Q e o sign (A i) (A i) d ∧ ro_positive Q e o d)
    (spoke : ∀ i, ¬ hs_form Q e o sign (A δ) (A i) o)
    (h : CycleProduct Q e o sign A F x) :
    ∃ y z, F (fun i _ => GramCross Q e o sign (A δ) (A i) (A i) (A δ)) y ∧
      F (fun i j => CycleTriangle Q e o sign (A δ) (A i) (A j)) z ∧
      ro_positive Q e o y ∧ am_mul Q e o x y z ∧ ¬ SameRow Q z o := by
  let E := fun i j => CycleEdge Q e o sign (A i) (A j)
  let Out := fun i => E δ i
  let Back := fun i => E i δ
  let Pair := fun i (_ : ι) => GramCross Q e o sign (A δ) (A i) (A i) (A δ)
  let Front := fun i j u => ∃ a b, Out i a ∧ E i j b ∧ am_mul Q e o a b u
  let Tri := fun i j => CycleTriangle Q e o sign (A δ) (A i) (A j)
  have all := fun i => fan_spokes w (diag δ) (diag i) (spoke i)
  obtain ⟨a,ha,ra⟩ := word_lift (U:=E) (V:=fun i _ => Out i) w path (by
    intro i _ _ _
    obtain ⟨a,ha⟩ := (all i).1
    exact ⟨a,ha,(cycle_edge_live w ha).1⟩) h
  obtain ⟨b,hb,rb⟩ := word_lift (U:=E) (V:=fun i _ => Back i) w path (by
    intro i _ _ _
    obtain ⟨b,hb⟩ := (all i).2
    exact ⟨b,hb,(cycle_edge_live w hb).1⟩) h
  have hb' := reindex_product (W:=Back) w pin path (fun i => (all i).2)
    (fun _ _ => cycle_edge_live w) (fun _ _ _ => cycle_edge_single w) hb
  obtain ⟨_,_,y,ay,hy⟩ := word_zip (U:=fun i _ => Out i) (V:=fun i _ => Back i)
    (Z:=Pair) w path (by
      intro i j p q hp hq
      have lp := cycle_edge_live w hp
      have lq := cycle_edge_live w hq
      obtain ⟨r,pq,_⟩ := am_total w lp.1 q
      exact ⟨lp.1,lq.1,r,pq,((cycle_pair w pin).mp ⟨p,q,hp,hq,pq⟩).1⟩) ha hb
  obtain ⟨_,rx,u,ax,hu⟩ := word_zip (U:=fun i _ => Out i) (V:=E) (Z:=Front) w path (by
    intro i j p q hp hq
    have rp := (cycle_edge_live w hp).1
    obtain ⟨r,pq,_⟩ := am_total w rp q
    exact ⟨rp,(cycle_edge_live w hq).1,r,pq,p,q,hp,hq,pq⟩) ha h
  obtain ⟨_,_,z,ub,hz⟩ := word_zip (U:=Front) (V:=fun _ j => Back j) (Z:=Tri) w path (by
    rintro i j p q ⟨l,m,hl,hm,lm⟩ hq
    have rp := am_closed w lm (cycle_edge_live w hm).1
    obtain ⟨r,pq,_⟩ := am_total w rp q
    exact ⟨rp,(cycle_edge_live w hq).1,r,pq,l,m,q,p,hl,hm,hq,lm,pq⟩) hu hb'
  have py := word_product (U:=Pair) path (ro_positive Q e o)
    (fun i _ _ => fan_positive w (diag δ) (diag i) (spoke i))
    (fun _ _ _ r s p => ⟨ro_product w r.1 s.1 p,aq_live w p r.2 s.2⟩) hy
  obtain ⟨_,xy,_⟩ := am_total w rx y
  have eq := am_assoc w (aq_comm w ax rx) ay ub xy
  exact ⟨y,z,hy,hz,py,am_move w xy am_refl am_refl (am_rev eq),
    aq_live w (am_move w xy am_refl am_refl (am_rev eq)) (cycle_live w path h).2 py.2⟩

#print axioms based_triangles
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
