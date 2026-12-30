import BYhDown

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Both readings on G and the square comparison on H use the
    identical interval, signed multiplier and endpoint square. -/
def BYhTogether (Q : X → X → Prop) (e o : X) (G H : X → X → Prop) : Prop :=
  ∀ m b l, rc_count Q e o m → ¬ SameRow Q m o → rc_count Q e o b → rc_count Q e o l →
    ∃ n r, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧ IntrinsicSum Q n l r ∧
      ∀ x u v s y t a, rc_count Q e o x → Within Q e o n x → Within Q e o x r →
        BOTotal Q e o G x u → BOTotal Q e o (BSmSize Q e o G) x v →
        am_mul Q e o x x s → am_mul Q e o m u y → BOTotal Q e o H x t → am_mul Q e o m t a →
        Box Q e o y v ∧ Box Q e o y s ∧ Box Q e o a s

theorem byh_together (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : Within Q e o i j) (other : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) j) : BYhTogether Q e o G H := by
  intro m b l hm nm hb hl
  have src := (bu_reading w hA hB mask).1
  have thin := (bo_replace w src src (fun a _ _ ha na => src.2.2 a a _ _ ha na am_refl)
    other am_refl).mp fade
  obtain ⟨d,hd,late⟩ := thin m hm nm
  obtain ⟨q,hq,both⟩ := bb_middle_after w hb hd
  obtain ⟨n,r,hn,nz,qn,nr,good⟩ :=
    byh_down w hA hB mask nh path ij fade m q l hm nm hq hl
  obtain ⟨bn,dn,_⟩ := both n qn
  refine ⟨n,r,hn,nz,bn,nr,?_⟩
  intro x u v s y t a hx nx xr read cost xx mu upper mt
  have joint := good x u v s y hx nx xr read cost xx mu
  have xn : ¬ SameRow Q x o := by
    obtain ⟨p,hp,np⟩ := nx
    exact fun xo => nz (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hp)
      ((ag_rows w am_refl am_refl xo).mp np)).1
  exact ⟨joint.1,joint.2,late x t a s hx xn (within_trans w dn nx) upper mt xx⟩

#print axioms BYhTogether
#print axioms byh_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
