import RHWeakString

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}
variable {T T' : X → X → (X → X → X → Prop) → Prop}

/-- Evaluating a trial against itself gives two sums of squares. The
    variables x and y mark rows detected by the respective sums. -/
def DiagonalWork (Q : X → X → Prop) (e o z x y t : X) : Prop :=
  ∃ A m B, ro_real_square Q e o A ∧ ro_real_square Q e o m ∧
    (SameRow Q m o → SameRow Q x o) ∧ (SameRow Q m o → SameRow Q y o) ∧
    am_mul Q e o z m B ∧ IntrinsicSum Q A B t

theorem weak_edge_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (rp : Aligned Q e p)
    (xe : SameRow Q x ξ) (ye : SameRow Q y η) :
    ∃ t, WeakEdge Q e o K L d p x y ξ η t ∧ DiagonalWork Q e o z x x t := by
  have grp := an_group w
  obtain ⟨r,rr,pr,_⟩ := am_star_total w rp
  obtain ⟨u,rx,_⟩ := am_total w rr x
  obtain ⟨a,ua⟩ := grp.reversible.onto u y
  obtain ⟨A,aa,_⟩ := ap_total w a a
  obtain ⟨m,xx,_⟩ := ap_total w x x
  obtain ⟨B,zm,_⟩ := am_total w (am_closed w dd (ad_axis w dd)) m
  obtain ⟨t,ab⟩ := grp.reversible.toProbeSum.total A B
  have pair := (graph_pair_iff w k' l' dd aa (ap_compat w xx am_refl xe am_refl) zm).mpr ab
  have live := (ah_anisotropic w xx).mp
  exact ⟨t,⟨r,u,u,a,a,pr,rx,am_move w rx am_refl xe am_refl,ua,
    (ag_rows w am_refl am_refl ye).mp ua,pair⟩,A,m,B,ro_diag w aa,ro_diag w xx,live,live,zm,ab⟩

theorem work_join (w : rw_marked Q e o f M D P)
    (first : DiagonalWork Q e o z x u a) (second : DiagonalWork Q e o z y v b)
    (ab : IntrinsicSum Q a b t) : DiagonalWork Q e o z x y t := by
  obtain ⟨A,m,B,pA,pm,mx,_,zm,add⟩ := first
  obtain ⟨C,n,E,pC,pn,ny,_,zn,add'⟩ := second
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,ac⟩ := plus A C
  obtain ⟨s,mn⟩ := plus m n
  obtain ⟨p,zs,_⟩ := am_total w (ad_axis w zm) s
  have zero := fun h : SameRow Q s o =>
    ro_proper w pm pn ((ag_rows w am_refl am_refl h).mp mn)
  exact ⟨r,s,p,ro_add w pA pC ac,ro_add w pm pn mn,
    fun h => mx (zero h).1,fun h => ny (zero h).2,zs,
    raq_medial w add add' ac (ag_distrib w mn zm zn zs) ab⟩

/-- Every term uses the trial itself as a probe. No boundary
    representation is needed, even for a nonstationary trial. -/
theorem string_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (trial : T x y B₁) (xe : SameRow Q x ξ) (ye : SameRow Q y η) :
    ∃ t u, B₁ ξ η t ∧ DiagonalWork Q e o z x u t := by
  refine path (fun _ T => ∀ x y B ξ η, T x y B → SameRow Q x ξ → SameRow Q y η →
    ∃ t u, B ξ η t ∧ DiagonalWork Q e o z x u t) ?_ ?_ x y B₁ ξ η trial xe ye
  · rintro p b _ pe x y _ ξ η rfl xe ye
    obtain ⟨t,h,m⟩ := weak_edge_diagonal w k' l' dd (ad_axis w pe) xe ye
    exact ⟨t,x,h,m⟩
  rintro a U p b ih _ pa x y _ ξ η ⟨u,F,_,fst,rfl⟩ xe ye
  obtain ⟨r,v,test,m⟩ := ih x u F ξ u fst xe am_refl
  obtain ⟨s,h,n⟩ := weak_edge_diagonal w k' l' dd (ad_axis w pa) (am_refl (x:=u)) ye
  obtain ⟨t,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  exact ⟨t,u,⟨u,r,s,test,h,rs⟩,work_join w m n rs⟩

/-- The two intervals need not have the same endpoint, length, order,
    or edge readings. Every stationary mode visible at the join lies
    on the line. The proof does not use any recurrence. -/
theorem weak_join_line (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (first : WeakString Q e o K L i d p T) (second : WeakString Q e o K L j d q T')
    (trial : T o x B₁) (next : T' x y B₂)
    (live : ¬ SameRow Q x o) (endpt : SameRow Q y o)
    (closed : StationaryForm Q o (JoinForm Q B₁ B₂)) : Critical Q e o s := by
  have rd := az_diff_axis w (az_diff_axis w rs am_unit sa) rs ad
  obtain ⟨z,dd,_⟩ := am_total w rd d
  obtain ⟨c,_,dc,_⟩ := am_star_total w rd
  obtain ⟨r,_,test,m⟩ := string_diagonal w k' l' dd first trial am_refl am_refl
  obtain ⟨t,_,test',n⟩ := string_diagonal w k' l' dd second next am_refl endpt
  obtain ⟨v,rt⟩ := (an_group w).reversible.toProbeSum.total r t
  have vo := closed v ⟨x,r,t,test,test',rt⟩
  obtain ⟨A,mass,B,pA,pm,_,mx,zm,ab⟩ := work_join w m n rt
  have skew := graph_skew w pA ⟨pm,fun h => live (mx h)⟩ dd zm
    ((ag_rows w am_refl am_refl vo).mp ab) dc
  exact (residual_line w rs sa ad dc skew).mp am_refl

#print axioms DiagonalWork
#print axioms weak_edge_diagonal
#print axioms work_join
#print axioms string_diagonal
#print axioms weak_join_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
