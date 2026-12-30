import BWyRestrict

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A run need not say that s is a multiple of t. It does say
    that every negative contribution is at a power of a prime avoiding t.
    Restore exactly those readings, even if the other entries differ. -/
theorem bwy_run_mass (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (run : BWsRun Q e o A B h k)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G)) := by
  obtain ⟨C,F,H,target,all⟩ := run
  have data := (bo_layer w (bu_reading w hA hB mask).1 target).2
  intro t ht nt
  refine bwy_transfer_mass w hA hB mask nh target ?_ path ht nt
  intro u hu nu
  obtain ⟨s,hs,ns,mass,_,tests⟩ := all u hu nu
  refine bwy_support_mass w (bnp_only w (bsp_rough_data w data hs ns))
    (bnp_only w (bsp_rough_data w data hu nu)) ?_ mass
  intro d x read neg
  obtain ⟨p,j,hp,miss,_,pd,nj,dx,_,_⟩ := tests d x read neg
  refine .inl ⟨⟨p,j,hp,pd,nj⟩,.inr ⟨?_,dx⟩⟩
  intro q hq qd qu
  exact miss (cd_move w qu (am_rev (bnp_power_prime w hp pd hq qd)) am_refl)

/-- Split the existing conjunction at arbitrary, unrelated depths.
    The chain is the only factor indexed by k. -/
theorem bwy_run (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BWsRun Q e o A B h k ↔ BUIndependent Q e o A B k ∧
      (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G))) := by
  refine ⟨fun run => ⟨bws_chain w hA hB mask nh run,
    bwy_run_mass w hA hB mask nh run path⟩,?_⟩
  rintro ⟨⟨C,chain⟩,all⟩
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨H,target,good⟩ := bpy_steps w hA hB mask nh pick
  have data := (bu_reading w hA hB mask).1
  refine ⟨C,F,H,target,?_⟩
  intro t ht nt
  obtain ⟨s,hs,ns,tests,mass,common⟩ := bwy_restrict w hA hB mask nh target
    (fun _ => bwy_transfer_mass w hA hB mask nh path all target) good ht nt
  refine ⟨s,hs,ns,mass,common,?_⟩
  intro d x read neg
  obtain ⟨p,j,hp,miss,pow,nj,dx,samep⟩ :=
    bnp_support w data (bu_start am_refl am_refl) target read neg
  obtain ⟨pt,ph,steps⟩ := tests p hp miss
  exact ⟨p,j,hp,pt,ph,pow,nj,dx,samep,steps⟩

#print axioms bwy_run_mass
#print axioms bwy_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
