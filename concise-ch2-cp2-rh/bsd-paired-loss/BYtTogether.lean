import BYtFold
import BYtMajor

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

/-- A common threshold before the endpoint and the reading. Clear the
    total by n. Even the absolute sum before the two scans is small. -/
def BYtTogether (Q : X → X → Prop) (e o t d : X) (G : X → X → Prop) : Prop :=
  ∀ m j, rc_count Q e o m → IntrinsicSum Q m m j → ∃ b, rc_count Q e o b ∧
    ∀ n F x v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
    BOData Q e o F → BYtWeight Q e o t d F →
    BOTotal Q e o (BODiv Q e o G) n x →
    BOScan Q e o (BLAt Q e o G (BYjRest Q e o n F) n) o n v →
    ∃ u a z y,
      BOScan Q e o (BLAt Q e o (BODiv Q e o G) F n) o n u ∧
      BOScan Q e o (BSmSize Q e o (BLAt Q e o (BODiv Q e o G) F n)) o n a ∧
      BOScan Q e o (BLAt Q e o (BSmSize Q e o (BODiv Q e o G)) F n) o n z ∧
      Box Q e o u a ∧ Box Q e o a z ∧ BEBox Q e o j n n z ∧
      am_mul Q e o n x y ∧ IntrinsicSum Q u v y ∧
      (BEBox Q e o j e n x → BEBox Q e o m n n v) ∧
      (BEBox Q e o j n n v → BEBox Q e o m e n x)

theorem byt_inside (w : rw_marked Q e o f M D P) (hj : rc_count Q e o j)
    (ua : Box Q e o u a) (az : Box Q e o a z) (cap : BEBox Q e o j n n z) :
    BEBox Q e o j n n u := by
  obtain ⟨l,s,c,jz,nn,ns,limit⟩ := cap
  obtain ⟨r,ju,_⟩ := am_total w (cd_axis w hj) u
  exact ⟨r,s,c,ju,nn,ns,be_extent w (bk_upper w limit)
    (bq_box_mul w (be_self w hj) (be_extent w (bk_upper w az) ua) ju jz)⟩

theorem byt_together (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (bound : BYtBound Q e o t d (BODiv Q e o G)) :
    BYtTogether Q e o t d G := by
  intro m j hm mm
  have hj := count_add w hm hm mm
  have out := bo_repeat_data w data
  obtain ⟨b,hb,late⟩ := bound j hj
  refine ⟨b,hb,?_⟩
  intro n F x v hn nz bn coeff weight total rest
  have pr := bl_at_data w out coeff hn
  obtain ⟨u,scan⟩ := bo_exists w pr (rc_null am_refl) hn
  obtain ⟨a,abs,ua⟩ := bsm_size w pr scan
  obtain ⟨z,raw,az⟩ := byt_major w out (fun p v hp np hit => (weight p v hp np hit).1) abs
  have cap := late n hn nz bn F coeff weight z raw
  have small := byt_inside w hj ua az cap
  obtain ⟨y,sx,_⟩ := am_total w (cd_axis w hn) x
  have uv := byj_transfer w data coeff hn hn scan rest total sx
  have hx := bo_signed w (bo_sum_data w out) total
  have hv := bo_signed w (bl_at_data w data (byj_rest w coeff hn) hn) rest
  exact ⟨u,a,z,y,scan,abs,raw,ua,az,cap,sx,uv,byj_compare w hm mm hn hn nz hx hv sx uv small⟩

#print axioms BYtTogether
#print axioms byt_inside
#print axioms byt_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
