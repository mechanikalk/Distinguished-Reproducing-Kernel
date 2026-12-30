import BGRule
import BGReference
import BJVisible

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

variable {A₀ : X → Prop}
variable {C₀ : X → X → X → X → X → X → X → X → X → X → Prop}

theorem bg_one (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j)
    (npt : BJPoint Q e o c n j) (tr : BJTrace Q e o K L i p n)
    (bad : ¬ BPFromContact Q e o c n)
    (all : BFExact Q e o K L i p n q c W j k a)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (even : BJRule Q e o n c (BFEven Q e o n c W))
    (sources : ∀ z, BPFromContact Q e o c z ↔ BGExact Q e o K L i p n c W k z)
    (side : ∀ x U, BJPoint Q e o c x U → (A₀ x ↔ BJTrace Q e o K L i p x)) :
    BGOne Q e o n j c A₀ := by
  have an := (side n j npt).mpr tr
  have pos : ∀ {z Z}, BJPoint Q e o c z Z → BPFromContact Q e o c z → A₀ z :=
    fun pt hit => (side _ _ pt).mpr ((bj_bits all pt).2.2.mp hit).1
  obtain ⟨b,B,other,contact,ref⟩ := bg_reference w kc lc hi hp pn two en curve nn npt bad
  have ab := pos other contact
  refine ⟨npt,an,bad,⟨b,B,other,ab,contact⟩,bg_test all side even,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ => ⟨fun h => h,fun h => h⟩,fun _ => am_refl⟩,?_⟩
  intro J rule x U pt ax
  have yes : ∀ {z Z}, BJPoint Q e o c z Z → BPFromContact Q e o c z → J z Z := by
    intro z Z out hit
    obtain ⟨y,V,_,_,_,_,_,_,_,both,_,_,_,sq,_⟩ := (sources z).mp hit
    exact bg_yes rule both.1 ((side y V both.1.1).mpr sq) out (pos out hit)
  have byG : (J x U ↔ J n j) → (J x U ↔ BPFromContact Q e o c x ∨ J n j) :=
    fun h => ⟨fun k => .inr (h.mp k),fun k => k.elim (yes pt) h.mpr⟩
  rcases hs_row_cases w n x with same|ne
  · exact byG ((rule n j b B x U npt other pt an ab ax (bg_replace w ref same)).trans
      (rule n j b B n j npt other npt an ab an ref).symm)
  obtain ⟨z,Z,out,link,hit⟩ := bg_link w kc lc hi hp pn two en curve all npt tr bad trace even pt
    ((side x U pt).mp ax) ne
  rcases link with same|⟨_,_,line,_⟩
  · have hx := bs_move_contact w hit (am_rev same)
    exact ⟨fun _ => .inl hx,fun _ => yes pt hx⟩
  exact byG ((rule n j x U z Z npt pt out an ax (pos out hit) line).mp (yes out hit)).symm

theorem bg_gap (w : rw_marked Q e o f M D P)
    (vis : BJVisible Q e o K L i p n c W a C₀ s r)
    (pt : BJPoint Q e o c x U) :
    BJGap Q e o C₀ s r x ↔ BJTrace Q e o K L i p x := by
  have eq := fun t => vis.1 x t (zr_axis w pt.1)
  exact ⟨fun ⟨t,h,sq⟩ => ⟨t,(eq t).mp h,sq⟩,fun ⟨t,h,sq⟩ => ⟨t,(eq t).mpr h,sq⟩⟩

#print axioms bg_one
#print axioms bg_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
