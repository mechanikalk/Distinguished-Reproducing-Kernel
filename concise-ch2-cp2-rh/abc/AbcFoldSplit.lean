import AbcFoldTrial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d u g v n r x y z m s q t : X}

/-- Positive powers preserve the primes of the two endpoints.
    Each prime of d already divides g, so the product gains only
    the primes contributed by E. -/
theorem abc_fold_split_support (w : rw_marked Q e o f M D P) {H E p : X}
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dH : Within Q e o d H)
    (base : AbcPoint Q e o u g v n r) (out : AbcPoint Q e o x y z m s)
    (ux : rpow_at Q e o u d x) (vz : rpow_at Q e o v d z)
    (all : ∀ p, CountPrime Q e o p → Within Q e o p H → CountDvd Q e o p g)
    (hE : rc_count Q e o E) (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (hp : CountPrime Q e o p) :
    CountDvd Q e o p m ↔ CountDvd Q e o p n ∨ CountDvd Q e o p E := by
  obtain ⟨hu,hg,_,_,_,sum,⟨_,ug,prod⟩,_⟩ := base
  obtain ⟨hx,hy,_,_,_,add,⟨_,xy,last⟩,_⟩ := out
  have hv := count_add w hu hg sum
  have hq := count_mul w hd hE dE
  have old := abc_support_product w hu hg hv ug prod hp
  have lifted := abc_support_product w hx hy (count_add w hx hy add) xy last hp
  constructor
  · intro pm
    rcases lifted.mp pm with px|py|pz
    · exact .inl (old.mpr (.inl (abc_prime_of_power w hp hu ux px)))
    · rcases count_euclid w hp hg hq gq py with pg|pq
      · exact .inl (old.mpr (.inr (.inl pg)))
      rcases count_euclid w hp hd hE dE pq with pd|pE
      · have pg := all p hp (within_trans w (divisor_within w hp.1 nd pd) dH)
        exact .inl (old.mpr (.inr (.inl pg)))
      exact .inr pE
    exact .inl (old.mpr (.inr (.inr (abc_prime_of_power w hp hv vz pz))))
  rintro (pn|pE)
  · have nm := abc_dvd_product w (abc_dvd_product w (abc_fold_divides w hu nd ux)
      ⟨q,hq,gq⟩ ug xy) (abc_fold_divides w hv nd vz) prod last
    exact cd_trans w pn nm
  have pq := cd_trans w pE (show CountDvd Q e o E q from ⟨d,hd,aq_comm w dE (cd_axis w hE)⟩)
  exact lifted.mpr (.inr (.inl (cd_trans w pq ⟨g,hg,aq_comm w gq (cd_axis w hq)⟩)))

/-- Every prime of E lies above H because g contains all primes
    through H and E is coprime to the old product. The two disjoint
    divisibility tests therefore give an exact product of radicals. -/
theorem abc_fold_split (w : rw_marked Q e o f M D P) {H E : X}
    (hH : rc_count Q e o H) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dH : Within Q e o d H) (base : AbcPoint Q e o u g v n r)
    (out : AbcPoint Q e o x y z m s) (ux : rpow_at Q e o u d x)
    (vz : rpow_at Q e o v d z)
    (all : ∀ p, CountPrime Q e o p → Within Q e o p H → CountDvd Q e o p g)
    (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (dE : am_mul Q e o d E q) (gq : am_mul Q e o g q y)
    (cop : CountCoprime Q e o n E) (rough : AbcFoldRough Q e o H m t) :
    ∃ a b, AbcFoldRough Q e o H n a ∧ AbcRadical Q e o E b ∧ am_mul Q e o a b t := by
  have split := fun p (hp : CountPrime Q e o p) =>
    abc_fold_split_support w hd nd dH base out ux vz all hE dE gq hp
  obtain ⟨hv,_,hn,nn,_⟩ := abc_positive w base
  obtain ⟨hu,hg,_,_,_,_,⟨_,ug,prod⟩,rad⟩ := base
  obtain ⟨B,cut⟩ := abc_fold_prefix w hH
  obtain ⟨a,ra,_⟩ := abc_fold_rough w hH cut hn nn rad
  obtain ⟨b,rb⟩ := abc_radical_exists w hE nE
  have an' := (ra.2 n hn).mpr (fun _ _ pn _ => pn)
  have bE := (rb.2 E hE).mpr (fun _ _ _ _ pE => pE)
  have disjoint : CountCoprime Q e o a b := fun j hj ja jb =>
    cop j hj (cd_trans w ja an') (cd_trans w jb bE)
  have hits := (rough.2 t rough.1).mp (cd_self w rough.1)
  have at' := (ra.2 t rough.1).mpr fun p hp pn high =>
    hits p hp ((split p hp).mpr (.inl pn)) high
  have bt : CountDvd Q e o b t := by
    refine (rb.2 t rough.1).mpr ?_
    intro p hp np cover pE
    have prime := (count_image_prime w hp np).mpr cover
    refine hits p prime ((split p prime).mpr (.inr pE)) ((abc_order w hp hH).resolve_left ?_)
    intro low
    have pn := (abc_support_product w hu hg hv ug prod prime).mpr (.inr (.inl (all p prime low)))
    exact prime.2.2.1 (cop p hp pn pE)
  obtain ⟨C,hC,ab⟩ := cd_mul w ra.1 rb.1
  have Ct := crt_product_dvd w ra.1 rb.1 ab disjoint at' bt
  have tC : CountDvd Q e o t C := by
    refine (rough.2 C hC).mpr ?_
    intro p hp pm high
    rcases (split p hp).mp pm with pn|pE
    · exact (ra.2 C hC).mp ⟨b,rb.1,ab⟩ p hp pn high
    exact (rb.2 C hC).mp ⟨a,ra.1,aq_comm w ab (cd_axis w rb.1)⟩
      p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) pE
  exact ⟨a,b,ra,rb,am_move w ab am_refl am_refl (cd_antisymm w Ct tC)⟩

#print axioms abc_fold_split_support
#print axioms abc_fold_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
