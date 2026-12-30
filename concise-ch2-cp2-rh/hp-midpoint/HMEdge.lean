import HMProbe
import HMAdd
import HMSimple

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


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

variable {N₁ O₁ U₁ V₁ Z₁ : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}

/-- On the repeated edge the unit test has coordinates (1,0).
    Its successor has coordinates (0,1). -/
theorem hm_edge_seed (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) :
    ∃ N O, HORep Q e o r N e o ∧ HORep Q e o r O o e ∧
      HMProbe Q e o HOPlaces (HOSum Q o) (HOEdge Q e o K L p) (fun _ b => b) N ∧
      HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) N O ∧
      HTPair Q e o (HOSum Q o) O O q := by
  let N := (HORow e o e,(o,fun _ : X → X → X => o))
  have rq := am_star_axis w (ro_self w (ho_positive w pr pn en).1)
  have rr := am_star_axis w (am_star_rev w pr)
  have rep : HORep Q e o r N e o :=
    ⟨ho_row,o,o,⟨am_zero_left,am_zero_left⟩,am_zero_right w rr,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  obtain ⟨O,ro'⟩ := ho_present w k' l' pr o e
  have act := ho_make w k' l' pr pn en rep ro' (am_zero_right w rq) am_refl
  have vn := ho_valid act.1
  have vo := ho_valid act.2.1
  obtain ⟨t,nn⟩ := ht_pair_total w (ho_idx w) vn vn
  have te := ap_unique w (ho_first w pr pn en rep rep nn) (ap_scalar w am_unit)
  obtain ⟨a,b,low,high,ab⟩ := nn
  obtain ⟨u,oo⟩ := ht_pair_total w (ho_idx w) vo vo
  obtain ⟨m,ee,qm⟩ := ho_second w pr pn en ro' ro' oo
  have uq := am_congr w qm (am_one_right w rq) am_refl (ap_unique w ee (ap_scalar w am_unit))
  obtain ⟨c,d,left,right,cd⟩ := oo
  refine ⟨N,O,rep,ro',⟨act.1,?_,⟨a,b,low,high,(ag_rows w am_refl am_refl te).mp ab⟩,?_,?_⟩,act,
    c,d,left,right,(ag_rows w am_refl am_refl uq).mp cd⟩
  · rintro Y x t ry yx ⟨a,b,l,h,sum⟩
    obtain ⟨z,yz,_⟩ := am_total w ry.1 (Y.1.2 (fun a _ => a))
    have atY : HOAt Q e o Y.1 z x := ⟨yz,yx⟩
    obtain ⟨i,j,zo,xe,ij⟩ := ho_read w atY rep.1 l
    have ja := (rc_add_zero w (ap_unique w zo (weak_zero w z))).mp (an_swap w ij)
    exact ap_compat w xe am_refl am_refl (am_trans ja
      ((rc_add_zero w (ht_read_zero w h (.inr am_refl))).mp sum))
  · rintro _ ((empty|rfl)|rfl) x mul
    · exact empty.elim
    · exact am_closed w mul (am_null w)
    exact am_closed w mul am_unit
  exact fun _ _ _ mul => am_closed w mul (am_null w)

/-- Read the candidate (h,1) against an arbitrary observed state
    using only the first two midpoint tests. -/
theorem hm_edge_read (w : rw_marked Q e o f M D P)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (unit : HORep Q e o r N₁ e o) (next : HORep Q e o r O₁ o e)
    (rep : HORep Q e o r U₁ h e) (state : HORep Q e o r Z₁ x y) (hs : am_star Q e o h s)
    (zn : HTPair Q e o (HOSum Q o) Z₁ N₁ a) (zo : HTPair Q e o (HOSum Q o) Z₁ O₁ b)
    (zu : HTPair Q e o (HOSum Q o) Z₁ U₁ t) :
    ∃ c, am_mul Q e o s a c ∧ IntrinsicSum Q c b t := by
  have xe := ho_first w pr pn en state unit zn
  obtain ⟨u,ye,qu⟩ := ho_second w pr pn en state next zo
  obtain ⟨c,v,d,xh,yv,qv,cd⟩ := ho_metric w pr pn en state rep zu
  have rh := am_star_axis w hs
  obtain ⟨m,sa,_⟩ := am_total w (am_star_axis w (am_star_rev w hs)) a
  have cm := ap_unique w xh (aq_second w xe hs (am_one_right w rh) sa)
  exact ⟨m,sa,(ag_rows w cm (am_congr w qv qu am_refl (ap_unique w yv ye)) am_refl).mp cd⟩

#print axioms hm_edge_seed
#print axioms hm_edge_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
