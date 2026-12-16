import SignedFocusRows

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

theorem hs_focus_reach (s : hs_focus Q e o)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (al : Aligned Q x y)
    (diff : ¬ SameRow Q x y) :
    ∃ v, ¬ Origin Q v ∧ Aligned Q e v ∧ ¬ SameRow Q e v := by
  obtain ⟨_,_,_,a,d,xa,h,ea⟩ := hs_focus_path s nx
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨v,vb⟩ := h.1.2.1 b
  have nb : ¬ Origin Q b := fun z => ny ((d.origin yb).mpr z)
  have ab := (ir_aligned d xa yb).mp al
  have eb := total_aligned_flip ((h.1.2.2 ea b).mpr (total_aligned_flip ab))
  refine ⟨v,fun z => nb ((sc_origin h vb).mp z),(h.1.2.2 vb e).mpr eb,?_⟩
  intro row
  have same := (ge_rows h ea vb).mp row
  exact diff ((hs_focus_transport s (hs_focus_bridge d) xa yb).mpr same)

theorem hs_focus_spread (s : hs_focus Q e o)
    (nx : ¬ Origin Q x) (ny : ¬ Origin Q y) (al : Aligned Q x y)
    (diff : ¬ SameRow Q x y) (nk : ¬ Origin Q k) :
    ∃ u, ¬ Origin Q u ∧ Aligned Q k u ∧ ¬ SameRow Q k u := by
  obtain ⟨v,nv,ev,apart⟩ := hs_focus_reach s nx ny al diff
  obtain ⟨_,_,_,a,d,ka,h,ea⟩ := hs_focus_path s nk
  obtain ⟨b,vb⟩ := h.1.1 v
  obtain ⟨u,ub⟩ := d.right b
  have nb : ¬ Origin Q b := fun z => nv ((sc_origin h vb).mpr z)
  have eb := (h.1.2.2 vb e).mp ev
  have ab := total_aligned_flip ((h.1.2.2 ea b).mp (total_aligned_flip eb))
  refine ⟨u,fun z => nb ((d.origin ub).mp z),(ir_aligned d ka ub).mpr ab,?_⟩
  intro row
  have same := (hs_focus_transport s (hs_focus_bridge d) ka ub).mp row
  exact apart ((ge_rows h ea vb).mpr same)

/-- Three distinct rows on one line give a second live row on
    every ray. The center of the first line is moved to the blank. -/
theorem hs_focus_third (s : hs_focus Q e o) (xy : ¬ SameRow Q x y)
    (xz : ¬ SameRow Q x z) (yz : ¬ SameRow Q y z) (tri : hs_col Q x y z)
    (nk : ¬ Origin Q k) :
    ∃ u, ¬ Origin Q u ∧ Aligned Q k u ∧ ¬ SameRow Q k u := by
  obtain ⟨_,g,ox⟩ := hs_focus_hom s x
  obtain ⟨a,ay⟩ := g.2.1 y
  obtain ⟨b,bz⟩ := g.2.1 z
  have na : ¬ Origin Q a := fun h => xy ((hs_focus_transport s g ox ay).mp (hs_shift_blank s.2.1 h))
  have nb : ¬ Origin Q b := fun h => xz ((hs_focus_transport s g ox bz).mp (hs_shift_blank s.2.1 h))
  have ab := (hs_col_pivot s.2.1).mp ((g.2.2 ox ay bz).mpr tri)
  exact hs_focus_spread s na nb ab (fun h => yz ((hs_focus_transport s g ay bz).mp h)) nk

theorem hs_focus_miss (s : hs_focus Q e o)
    (diff : ¬ SameRow Q x y) (xk : Q x k) (yk : Q y k) (xl : Q x l) (yl : Q y l)
    (nv : ¬ Origin Q v) (kv : Aligned Q k v) (apart : ¬ SameRow Q k v) :
    ¬ ∃ z, Q v z ∧ Q l z := by
  rintro ⟨z,vz,lz⟩
  have nk : ¬ Origin Q k := fun h => h _ (s.1 _ _ xk)
  have none (t : X) (tk : Q t k) (tv : Q t v) : False :=
    apart (ge_touch kv (s.1 _ _ tk) (s.1 _ _ tv))
  have zl := s.1 _ _ lz
  have zv := s.1 _ _ vz
  obtain ⟨_,_,p,vk⟩ := hs_focus_orbit s nv nk (total_aligned_flip kv)
  obtain ⟨w,zw⟩ := p.2.1.1 z
  have wk := s.1 _ _ ((p.2.2 vk zw).mp vz)
  have col := hs_focus_pencil s diff (.inr ⟨l,xl,yl,zl⟩) (.inr ⟨k,xk,yk,wk⟩)
  rcases hs_col_read.mp col with ⟨xz,_⟩|⟨t,_,zt,wt⟩
  · exact none z ((ge_touch xz xl zl k).mp xk) zv
  exact none z ((ge_touch (p.2.1.aligned zw) zt wt k).mpr wk) zv

/-- To show that every contact of k is a contact of l, the
    contact being tested can itself supply a third point. This
    avoids assuming that a line contains three distinct rows. -/
theorem hs_focus_include (s : hs_focus Q e o) (diff : ¬ SameRow Q x y)
    (xk : Q x k) (yk : Q y k) (xl : Q x l) (yl : Q y l) (zk : Q z k) : Q z l := by
  rcases hs_focus_decide s x z with eq|xz
  · exact (eq l).mp xl
  rcases hs_focus_decide s y z with eq|yz
  · exact (eq l).mp yl
  have nk : ¬ Origin Q k := fun h => h x (s.1 _ _ xk)
  obtain ⟨v,nv,kv,apart⟩ := hs_focus_third s diff xz yz (.inr ⟨k,xk,yk,zk⟩) nk
  have vl := rw_align (.inr (hs_focus_miss s diff xk yk xl yl nv kv apart))
  have kl := ge_touch (hs_focus_join s nv kv vl) (s.1 _ _ xk) (s.1 _ _ xl)
  exact (rw_column s.1 kl).mp zk

theorem hs_focus_unique (s : hs_focus Q e o) (diff : ¬ SameRow Q x y)
    (xk : Q x k) (yk : Q y k) (xl : Q x l) (yl : Q y l) : SameRow Q k l := by
  intro z
  exact ⟨fun kz => s.1 _ _ (hs_focus_include s diff xk yk xl yl (s.1 _ _ kz)),
    fun lz => s.1 _ _ (hs_focus_include s diff xl yl xk yk (s.1 _ _ lz))⟩

theorem hs_focus_line (s : hs_focus Q e o) (diff : ¬ SameRow Q x y)
    (xk : Q x k) (yk : Q y k) : hs_col Q x y z ↔ Q z k := by
  refine ⟨?_,fun zk => .inr ⟨k,xk,yk,zk⟩⟩
  intro tri
  rcases hs_col_read.mp tri with ⟨al,_⟩|⟨l,xl,yl,zl⟩
  · exact (diff (ge_touch al xk yk)).elim
  exact hs_focus_include s diff xl yl xk yk zl

#print axioms hs_focus_reach
#print axioms hs_focus_spread
#print axioms hs_focus_third
#print axioms hs_focus_miss
#print axioms hs_focus_include
#print axioms hs_focus_unique
#print axioms hs_focus_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
