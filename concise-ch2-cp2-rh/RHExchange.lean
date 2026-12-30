import RHAxis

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

/-- Keep both arguments in place and conjugate only the answer. -/
def Exchanged (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) (x y z : X) : Prop :=
  ∃ a, L x y a ∧ am_star Q e o a z

/-- Each conjugated label has a unique original name on the marked axis. -/
theorem exchange_entry (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (star : am_star Q e o a b) :
    Exchanged Q e o L x y b ↔ L x y a := by
  refine ⟨?_,fun h => ⟨a,h,star⟩⟩
  rintro ⟨t,hit,tb⟩
  have eq := pin (rw_exact pin (am_star_axis w star))
    (am_star_congr w (am_star_rev w tb) (am_star_rev w star) am_refl)
  subst t
  exact hit

theorem exchange_output (w : rw_marked Q e o f M D P)
    (h : ac_partner Q e o x y a) : ∃ b, am_star Q e o a b := by
  obtain ⟨_,_,_,_,_,_,inv⟩ := h
  have ax : Aligned Q e a := by
    rcases inv with ⟨_,z⟩|m
    · exact am_along (am_null w) (am_rev z)
    exact ad_axis w (am_reverse w m)
  obtain ⟨b,_,star,_⟩ := am_star_total w ax
  exact ⟨b,star⟩

theorem exchange_probes (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (p : ProbeLaws Q e o K L) : ProbeLaws Q e o K (Exchanged Q e o L) := by
  intro x y
  obtain ⟨a,u,k,l,m,n,xy,xx,kx,lx,ku,lu,only⟩ := p x y
  obtain ⟨b,lb⟩ := exchange_output w ((l' _ _ _).mp lx)
  obtain ⟨c,nc⟩ := exchange_output w ((l' _ _ _).mp lu)
  refine ⟨a,u,k,b,m,c,xy,xx,kx,⟨l,lx,lb⟩,ku,⟨n,lu,nc⟩,?_⟩
  intro z
  constructor
  · rintro ⟨r,s,t,rr,kr,br,kt,ct,v⟩
    exact (only z).mp ⟨r,s,t,rr,kr,(exchange_entry w pin lb).mp br,
      kt,(exchange_entry w pin nc).mp ct,v⟩
  rintro rfl
  exact ⟨x,y,u,xx,kx,⟨l,lx,lb⟩,ku,⟨n,lu,nc⟩,xy⟩

theorem exchange_keeps {A : X → X → Prop} (h : KeepsLabels L A) :
    KeepsLabels (Exchanged Q e o L) A := by
  intro x y u v xu yv z
  constructor
  · rintro ⟨a,k,s⟩
    exact ⟨a,(h xu yv a).mp k,s⟩
  rintro ⟨a,k,s⟩
  exact ⟨a,(h xu yv a).mpr k,s⟩

/-- Even the second contact relation is unchanged. Its constant rows
    are precisely the origin row with the unit as its value. -/
theorem exchange_links (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    Equivalent (Links L) (Links (Exchanged Q e o L)) := by
  have zero : ∀ {u v}, ConstantRow L u v → u = o := fun h =>
    pin (rw_exact pin (am_null w)) (((hs_constant_cells w k l).2.mp h).1)
  have row : ConstantRow L o e := fun t => (l _ _ _).mpr (ac_unit w (ap_zero w t)).2
  have edges : ∀ x y, KernelEdges L x y ↔ KernelEdges (Exchanged Q e o L) x y := by
    intro x y
    constructor
    · rintro ⟨u,v,hit,r⟩
      have eq := zero r
      subst u
      exact ⟨o,e,⟨o,hit,am_star_zero⟩,fun t => ⟨e,row t,am_star_one⟩⟩
    rintro ⟨u,v,hit,r⟩
    obtain ⟨b,_,bv⟩ := r o
    have eq := zero (u := u) (v := b) (fun t => (exchange_entry w pin bv).mp (r t))
    subst u
    exact ⟨o,e,(exchange_entry w pin am_star_zero).mp hit,row⟩
  exact fun x y => or_congr (edges x y) (edges y x)

/-- Keeping the first face already retains the required input contacts. -/
theorem exchange_axis (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (link : Equivalent Q (Links K)) (h : AxisReturn Q e o K L) :
    AxisReturn Q e o K (Exchanged Q e o L) := by
  obtain ⟨_,read,reach,meeting,keep,g,A,B,m,oe,split,quiet,ge,d,b⟩ := h
  exact ⟨.inl link,exchange_probes w pin l read,reach,meeting,
    fun T t => ⟨(keep T t).1,exchange_keeps (L := L) (A := T) (keep T t).2⟩,
    g,A,B,m,oe,split,quiet,ge,d,exchange_keeps (L := L) (A := B) @b⟩

/-- Take a = 1 - i. Then (1 - a)³ = -i, so the partner reads i at
    (a,1). Its conjugated table reads the other quarter turn there. -/
theorem exchange_disagrees (w : rw_marked Q e o f M D P)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ a i j, ¬ SameRow Q i j ∧ L a e i ∧ Exchanged Q e o L a e j := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,nj,_,_,ne,ij,_,_,_,ji,_⟩ := an_quarter w en
  obtain ⟨b,eb⟩ := (an_group w).reversible.onto e i
  obtain ⟨a,ba,_⟩ := (an_group w).inverse b
  have rb := az_diff_axis w am_unit (ad_axis w ii) eb
  have ra := az_diff_axis w rb (am_null w) ba
  have hit : L a e i := (l _ _ _).mpr
    ⟨a,b,j,ap_scalar w ra,an_swap w ba,⟨i,n,eb,ii,nj⟩,.inr ji⟩
  exact ⟨a,i,j,ne,hit,i,hit,ij⟩

/-- The recording step only needs a constant origin row and a diagonal
    at the unit on each table. -/
theorem exchange_record (k : pure_record_ready K e) (l : pure_record_ready L e)
    (Z : Prop) (z : Z) : hs_member K L Z := by
  refine ⟨pure_record_write k (pure_record_write l z),?_⟩
  intro T chain
  have t : T := chain (fun P => P) z (fun _ => pure_record_write k)
    (fun _ => pure_record_write l)
  obtain ⟨_,_,c,uc,_⟩ := pure_record_write k t
  obtain ⟨_,_,d,ud,_⟩ := pure_record_write l t
  exact ⟨c.2.mpr uc,d.2.mpr ud⟩

/-- The compact face fixes the mark in either ordering. The opposite
    order fails at its marked diagonal. In the given order a different
    partner entry cannot satisfy the original equation. -/
theorem exchange_reject {V : X → X → X → Prop}
    (s : rax_solution (Links K) e K L) (pin : DistinctAxis (Links K) e)
    (w : rw_marked (Links K) e o f M D P)
    (k : ∀ x y z, K x y z ↔ ac_compact (Links K) e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner (Links K) e o x y z)
    (diff : ∃ a i j, ¬ SameRow (Links K) i j ∧ L a e i ∧ V a e j) :
    ∀ R t, ¬ rax_solution R t K V ∧ ¬ rax_solution R t V K := by
  have row : ConstantRow K o e := fun z => (k _ _ _).mpr (ac_unit w (ap_zero w z)).1
  intro R t
  constructor
  · intro bad
    obtain ⟨b,_,_,_,_,w',k',v⟩ := au_criterion.mp (rax_solution_iff.mp (hs_both_inputs bad).1)
    have te : t = e := pin (.inl rfl) (((hs_constant_cells w' k' v).1.mp row).2)
    have bo : b = o := pin (rw_exact pin (am_null w)) ((am_is_zero w).mp (ra_origin w'))
    subst t
    subst b
    obtain ⟨a,i,j,ne,ai,aj⟩ := diff
    exact ne (ac_partner_unique w ((l _ _ _).mp ai) ((v _ _ _).mp aj))
  intro bad
  obtain ⟨_,_,_,_,_,w',v,k'⟩ := au_criterion.mp (rax_solution_iff.mp (hs_both_inputs bad).2)
  have te : t = e := pin (.inl rfl) (((hs_constant_cells w' v k').2.mp row).2)
  subst t
  exact (hs_face_order s).1 (hs_face_order bad).2

/-- Both contact relations and all zero and unit readings survive.
    The new pair even records the complete axis test. -/
theorem exchange_faces (h : rax_solution Q e K L) (p : DistinctAxis Q e) :
    ∃ o V, Equivalent (Links L) (Links V) ∧
      (∀ x y, (L x y o ↔ V x y o) ∧ (L x y e ↔ V x y e)) ∧
      hs_member K V (AxisReturn (Links K) e o K V) ∧
      (∃ a i j, ¬ SameRow (Links K) i j ∧ L a e i ∧ V a e j) ∧
      ∀ R t, ¬ rax_solution R t K V ∧ ¬ rax_solution R t V K := by
  obtain ⟨s,pin,_⟩ := hs_exact_decode h p (Links K) (.inl (fun _ _ => Iff.rfl))
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have links := exchange_links w pin k l
  have axis := exchange_axis w pin l (fun _ _ => Iff.rfl) (axis_return w pin k l s)
  have diff := exchange_disagrees w l
  have origin := (hs_exact_bit_names w pin s k l (F := L) (.inr rfl)).1 o
  obtain ⟨⟨a,ka,_⟩,⟨b,lb,_⟩⟩ := ac_total w e e
  obtain ⟨c,bc⟩ := exchange_output w lb
  have ready : pure_record_ready K e :=
    ⟨o,ra_origin w,fun t => (k _ _ _).mpr (ac_unit w (ap_zero w t)).1,a,(k _ _ _).mpr ka⟩
  have other : pure_record_ready (Exchanged (Links K) e o L) e :=
    ⟨o,fun y q => origin.mpr rfl y ((links o y).mpr q),
      fun t => ⟨e,(l _ _ _).mpr (ac_unit w (ap_zero w t)).2,am_star_one⟩,
      c,b,(l _ _ _).mpr lb,bc⟩
  exact ⟨o,_,links,fun _ _ => ⟨(exchange_entry w pin am_star_zero).symm,
    (exchange_entry w pin am_star_one).symm⟩,
    exchange_record ready other _ axis,diff,exchange_reject s pin w k l diff⟩

/-- An unconditional instance on the constructed geometry. -/
theorem exchange_model :
    ∃ (X : Type) (K L V : X → X → X → Prop) (e o : X),
      Concise.ContactInput.datum (Links K) ∧ rax_solution (Links K) e K L ∧
      Equivalent (Links L) (Links V) ∧
      (∀ x y, (L x y o ↔ V x y o) ∧ (L x y e ↔ V x y e)) ∧
      hs_member K V (AxisReturn (Links K) e o K V) ∧
      (∃ a i j, ¬ SameRow (Links K) i j ∧ L a e i ∧ V a e j) ∧
      ∀ R t, ¬ rax_solution R t K V ∧ ¬ rax_solution R t V K := by
  obtain ⟨X,Q,e,K,L,h,p⟩ := hs_direct_entry
  obtain ⟨s,_,datum⟩ := hs_exact_decode h p (Links K) (.inl (fun _ _ => Iff.rfl))
  obtain ⟨o,V,rest⟩ := exchange_faces h p
  exact ⟨X,K,L,V,e,o,datum,s,rest⟩

#print axioms Exchanged
#print axioms exchange_entry
#print axioms exchange_output
#print axioms exchange_probes
#print axioms exchange_keeps
#print axioms exchange_links
#print axioms exchange_axis
#print axioms exchange_disagrees
#print axioms exchange_record
#print axioms exchange_reject
#print axioms exchange_faces
#print axioms exchange_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
