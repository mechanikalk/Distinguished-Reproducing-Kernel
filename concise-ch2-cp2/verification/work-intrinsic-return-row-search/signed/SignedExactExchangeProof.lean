import SignedExactExchange
import SignedExactProbes
import SignedExactWhole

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

/-- Unfold just the logical tests on the two sorts of movement. -/
theorem hs_exact_exchange_parts :
    hs_exact_exchange Q e o ↔
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
      (∃ x y, Aligned Q x y ∧ Q x y) ∧ (∃ b, ¬ Aligned Q e b) ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a) ∧
      (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
        H x u → A u y → A x v → H v z → z=y) ∧
      ∃ G, hs_col_action Q G ∧ G o e := by
  constructor
  · rintro ⟨sym,zero,ax,away,turn,root,swap,G,oe,left,right,triples⟩
    refine ⟨sym,zero,ax,away,?_,root,swap,G,⟨left,right,?_⟩,oe⟩
    · intro x xe
      obtain ⟨a,V,xa,ea,l,r,edge⟩ := turn x xe
      exact ⟨a,V,⟨l,r,edge⟩,xa,ea⟩
    intro x y z a b c xa yb zc
    exact hs_col_read.trans ((triples xa yb zc).trans hs_col_read.symm)
  rintro ⟨sym,zero,ax,away,turn,root,swap,G,g,oe⟩
  refine ⟨sym,zero,ax,away,?_,root,swap,G,oe,g.1,g.2.1,?_⟩
  · intro x xe
    obtain ⟨a,V,d,xa,ea⟩ := turn x xe
    exact ⟨a,V,xa,ea,d.left,d.right,d.edge⟩
  intro x y z a b c xa yb zc
  exact hs_col_read.symm.trans ((g.2.2 xa yb zc).trans hs_col_read)

/-- Comparing just two starting names determines all scalar names.
    Apply a movement twice and exchange it with a change to an
    indistinguishable row. On blank rows use the identity instead.
    The same order test supplies the common mixed corner. -/
theorem hs_exact_exchange_joint (zero : Origin Q o)
    (root : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a)
    (swap : ∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
      H x u → A u y → A x v → H v z → z=y) :
    DistinctAxis Q e ∧ hs_rectangle Q e := by
  have twins : pmv_pair Q (SameRow Q) Eq := by
    refine ⟨⟨fun x => ⟨x,am_refl⟩,fun x => ⟨x,am_refl⟩,?_⟩,(hs_exact_id Q).2.1,?_⟩
    · intro x y xy k
      constructor
      · rintro ⟨u,r,h⟩
        exact ⟨u,r,am_trans h xy⟩
      rintro ⟨u,r,h⟩
      exact ⟨u,r,am_trans h (am_rev xy)⟩
    intro x y a b xa yb hit
    subst b
    exact (xa y).mp hit
  constructor
  · intro x y rx yx
    rcases root x (rw_align rx) with blank|⟨H,J,u,h,eu,ux⟩
    · have ox := hs_shift_blank zero blank
      exact swap _ _ _ _ twins (hs_exact_id Q) o x x o y (.inr rfl)
        ox rfl rfl (am_trans ox (am_rev yx))
    exact swap _ _ _ _ twins (pmv_join h h) e e x x y (.inl rfl)
      am_refl ⟨u,eu,ux⟩ ⟨u,eu,ux⟩ (am_rev yx)
  intro a b ea eb
  rcases root a ea with za|⟨H,J,u,h,eu,ua⟩
  · exact .inl za
  rcases root b eb with zb|⟨A,B,p,m,ep,pb⟩
  · exact .inr (.inl zb)
  obtain ⟨v,ve⟩ := h.2.1.2.1 e
  obtain ⟨q,qe⟩ := m.2.1.2.1 e
  obtain ⟨t,ut⟩ := m.1.1 u
  obtain ⟨s,ps⟩ := h.1.1 p
  have eq := swap H J A B h m e u t p s (.inl rfl) eu ut ep ps
  subst s
  exact .inr (.inr ⟨u,v,p,q,t,⟨H,J,h,eu,ve⟩,⟨H,J,h,ua,ve⟩,
    ⟨A,B,m,ep,qe⟩,⟨A,B,m,pb,qe⟩,⟨H,J,h,ps,ve⟩,⟨A,B,m,ut,qe⟩⟩)

/-- Recover every probe before introducing any scalar operation. -/
theorem hs_exact_exchange_forward (h : hs_exact_exchange Q e o) :
    hs_exact_scan Q e o ∧ ¬ Origin Q e := by
  obtain ⟨sym,zero,ax,⟨b,away⟩,turn,root,swap,G,g,oe⟩ := hs_exact_exchange_parts.mp h
  obtain ⟨pin,joint⟩ := hs_exact_exchange_joint zero root swap
  have base : hs_focus Q e o :=
    ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single joint) al,turn,G,e,b,g,oe,away⟩
  have ne := hs_focus_live base
  refine ⟨hs_exact_scan_parts.mpr ⟨sym,zero,?_,turn,joint,G,g,oe⟩,ne⟩
  intro x ex
  have rx := rw_exact pin ex
  rcases hs_focus_status base x with empty|live
  · refine .inr ⟨b,?_⟩
    intro y ey
    refine ⟨fun by' => ?_,?_⟩
    · rcases hs_focus_status base y with yz|ny
      · exact pin rx (hs_shift_blank yz empty)
      exact (away (hs_focus_join base ny ey (total_aligned_flip by'))).elim
    rintro rfl
    exact total_aligned_flip (hs_col_blank empty b)
  obtain ⟨t,xt,hit⟩ := hs_focus_axial base ax live
  refine .inl ⟨t,hs_focus_join base live ex xt,?_⟩
  intro y ey
  exact ⟨fun yt => pin rx (ge_touch (hs_focus_join base ne (total_aligned_flip ey) ex) yt hit),
    fun yx => yx.symm ▸ hit⟩

/-- Reverse the construction at the original reference, without
    passing to a marked chart. The order test is literal equality,
    including at the blank. -/
theorem hs_exact_exchange_iff :
    hs_exact_exchange Q e o ↔ hs_exact_scan Q e o ∧ ¬ Origin Q e := by
  refine ⟨hs_exact_exchange_forward,?_⟩
  rintro ⟨s,ne⟩
  obtain ⟨sym,zero,read,turn,joint,move⟩ := hs_exact_scan_parts.mp s
  have eo := total_aligned_flip (hs_col_blank zero e)
  have ax : ∃ x y, Aligned Q x y ∧ Q x y := by
    rcases read e am_unit with ⟨a,ea,p⟩|⟨a,p⟩
    · exact ⟨e,a,ea,(p e am_unit).mpr rfl⟩
    have eq := (p o eo).mp (total_aligned_flip (hs_col_blank zero a))
    exact (ne (eq ▸ zero)).elim
  obtain ⟨b,p⟩ := (read o eo).resolve_left (fun ⟨a,_,r⟩ => zero a ((r o eo).mpr rfl))
  have away : ¬ Aligned Q e b := by
    intro eb
    have eq := (p e am_unit).mp (total_aligned_flip eb)
    exact ne (eq.symm ▸ zero)
  have off : ¬ ∀ y, Aligned Q e y := fun all => away (all b)
  have test := hs_rectangle_single joint
  refine hs_exact_exchange_parts.mpr ⟨sym,zero,ax,⟨b,away⟩,turn,?_,?_,move⟩
  · intro a ea
    rcases hs_orbit_roots sym zero off test a ea with blank|⟨H,J,u,h,eu,ua⟩
    · exact .inl blank
    exact .inr ⟨H,J,u,pmv_of h,eu,ua⟩
  intro H J A B h m x u y v z start xu uy xv vz
  have first := hs_orbit_reflect sym zero off test h
  have second := hs_orbit_reflect sym zero off test m
  have row := hs_rectangle_order sym zero off ne joint first second xu uy xv vz
  have ey : Aligned Q e y := by
    have pair := sc_join first second
    have xy : Chain H A x y := ⟨u,xu,uy⟩
    rcases start with rfl|rfl
    · exact pair.1.aligned xy
    exact total_aligned_flip (hs_col_blank ((sc_origin pair xy).mp zero) e)
  exact hs_exact_scan_names s (rw_exact (hs_exact_scan_names s) ey) (am_rev row)

/-- No unit selection, arithmetic operation or family is supplied. -/
theorem hs_exact_exchange_datum :
    Concise.ContactInput.datum Q ↔ ∃ e o, hs_exact_exchange Q e o := by
  constructor
  · intro h
    obtain ⟨⟨e,o,s⟩,x,y,xy⟩ := hs_exact_scan_datum.mp h
    have live := ((hs_exact_scan_split s).resolve_right
      (fun all => xy ((all x).trans (all y).symm))).1
    exact ⟨e,o,hs_exact_exchange_iff.mpr ⟨s,live⟩⟩
  rintro ⟨e,o,h⟩
  obtain ⟨s,ne⟩ := hs_exact_exchange_forward h
  have zero := (hs_exact_scan_parts.mp s).2.1
  exact (hs_exact_scan_normal s (fun all => ne ((all e).symm ▸ zero))).1

#print axioms hs_exact_exchange_parts
#print axioms hs_exact_exchange_joint
#print axioms hs_exact_exchange_forward
#print axioms hs_exact_exchange_iff
#print axioms hs_exact_exchange_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
