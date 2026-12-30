import RHSampleMeasurements

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f l n k : X} {S : X × X → Prop}

/-- A bidegree in the fiber over l has two internal counts with sum l. -/
def report_fiber (Q : X → X → Prop) (e o l : X) (p : X × X) :=
  rc_count Q e o p.1 ∧ rc_count Q e o p.2 ∧ IntrinsicSum Q p.1 p.2 l

/-- The two factors of the existing band grid are precisely these fibers. -/
theorem report_band_cell {r s u v : X} :
    BandCell Q e o l r s u v ↔
      report_fiber Q e o l (r,u) ∧ report_fiber Q e o l (s,v) := by
  constructor
  · rintro ⟨hr,hs,hu,hv,ru,sv⟩
    exact ⟨⟨hr,hu,ru⟩,hs,hv,sv⟩
  rintro ⟨⟨hr,hu,ru⟩,hs,hv,sv⟩
  exact ⟨hr,hs,hu,hv,ru,sv⟩

theorem report_fiber_nonempty (w : rw_marked Q e o f M D P) :
    (∃ p, report_fiber Q e o l p) ↔ rc_count Q e o l := by
  constructor
  · rintro ⟨p,h,k,s⟩
    exact count_add w h k s
  intro hl
  exact ⟨(o,l),rc_null am_refl,hl,((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1⟩

/-- #287. A nonempty subset is stable under every relabeling of the fiber
    exactly when it is the whole fiber. Here relabelings include constants. -/
theorem report_fiberwise (sub : ∀ p, S p → report_fiber Q e o l p) (hit : ∃ p, S p) :
    (∀ g : X × X → X × X, (∀ p, report_fiber Q e o l p → report_fiber Q e o l (g p)) →
      ∀ p, S p → S (g p)) ↔ (∀ p, S p ↔ report_fiber Q e o l p) := by
  obtain ⟨a,ha⟩ := hit
  constructor
  · exact fun stable p => ⟨sub p,fun hp => stable (fun _ => p) (fun _ _ => hp) a ha⟩
  exact fun full g hg p hp => (full (g p)).mpr (hg p (sub p hp))

/-- Count names can be compared constructively on the pinned axis. -/
theorem report_count_cases (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (hk : rc_count Q e o k) : n = k ∨ n ≠ k := by
  have step : ∀ {a b d : X}, rc_count Q e o b → rc_count Q e o d →
      IntrinsicSum Q a d b → a = b ∨ a ≠ b := by
    intro a b d hb hd ad
    rcases rc_cases hd with z|⟨c,hc,cd⟩
    · exact .inl (pin (rw_exact pin (am_star_axis w (rc_self w hb))) ((rc_add_zero w z).mp ad))
    right
    intro same
    subst b
    have g := an_group w
    have dz := g.cancel ad (g.reversible.toProbeSum.zero g.origin a).2 am_refl
    exact am_one_live w (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w (count_one w))
      ((ag_rows w am_refl am_refl dz).mp cd)).2
  obtain ⟨d,hd,nd|kd⟩ := rc_distance w hn hk
  · exact step hk hd nd
  rcases step hn hd kd with eq|ne
  · exact .inl eq.symm
  exact .inr (fun h => ne h.symm)

/-- A permutation is represented by its graph on F. Every point has exactly
    one image and one preimage in F. No choice of a function is required. -/
def report_permutation (F : X × X → Prop) (R : X × X → X × X → Prop) :=
  (∀ x, F x → ∃ y, F y ∧ R x y ∧ ∀ z, F z → R x z → z = y) ∧
  (∀ y, F y → ∃ x, F x ∧ R x y ∧ ∀ z, F z → R z y → z = x)

/-- Transpose two bidegrees of the same level, fixing every other pair. -/
theorem report_band_swap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {a b : X × X} (ha : report_fiber Q e o l a) (hb : report_fiber Q e o l b) :
    ∃ R, report_permutation (report_fiber Q e o l) R ∧ R a b := by
  let F := report_fiber Q e o l
  have cmp : ∀ x y, F x → F y → x = y ∨ x ≠ y := by
    intro x y hx hy
    rcases report_count_cases w pin hx.1 hy.1 with h|ne
    · rcases report_count_cases w pin hx.2.1 hy.2.1 with k|nk
      · exact .inl (Prod.ext h k)
      exact .inr (fun eq => nk (congrArg Prod.snd eq))
    exact .inr (fun eq => ne (congrArg Prod.fst eq))
  let R := fun x y => (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x ≠ a ∧ x ≠ b ∧ y = x)
  have rev : ∀ x y, R x y → R y x := by
    rintro x y (⟨h,k⟩|⟨h,k⟩|⟨m,n,rfl⟩)
    · exact .inr (.inl ⟨k,h⟩)
    · exact .inl ⟨k,h⟩
    exact .inr (.inr ⟨m,n,rfl⟩)
  have forward : ∀ x, F x → ∃ y, F y ∧ R x y ∧ ∀ z, F z → R x z → z = y := by
    intro x hx
    rcases cmp x a hx ha with xa|na
    · refine ⟨b,hb,.inl ⟨xa,rfl⟩,?_⟩
      rintro z _ (⟨_,zb⟩|⟨xb,za⟩|⟨na,_⟩)
      · exact zb
      · exact za.trans (xa.symm.trans xb)
      exact (na xa).elim
    rcases cmp x b hx hb with xb|nb
    · refine ⟨a,ha,.inr (.inl ⟨xb,rfl⟩),?_⟩
      rintro z _ (⟨xa,_⟩|⟨_,za⟩|⟨_,nb,_⟩)
      · exact (na xa).elim
      · exact za
      exact (nb xb).elim
    refine ⟨x,hx,.inr (.inr ⟨na,nb,rfl⟩),?_⟩
    rintro z _ (⟨xa,_⟩|⟨xb,_⟩|⟨_,_,zx⟩)
    · exact (na xa).elim
    · exact (nb xb).elim
    exact zx
  refine ⟨R,⟨forward,?_⟩,.inl ⟨rfl,rfl⟩⟩
  intro y hy
  obtain ⟨x,hx,yx,only⟩ := forward y hy
  exact ⟨x,hx,rev y x yx,fun z hz zy => only z hz (rev z y zy)⟩

/-- #287 also holds when only permutations are allowed. -/
theorem report_fiberwise_permutations (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sub : ∀ p, S p → report_fiber Q e o l p) (hit : ∃ p, S p) :
    (∀ R, report_permutation (report_fiber Q e o l) R →
      ∀ p q, S p → report_fiber Q e o l q → R p q → S q) ↔
    (∀ p, S p ↔ report_fiber Q e o l p) := by
  constructor
  · intro stable q
    refine ⟨sub q,?_⟩
    intro hq
    obtain ⟨p,hp⟩ := hit
    obtain ⟨R,perm,pq⟩ := report_band_swap w pin (sub p hp) hq
    exact stable R perm p q hp hq pq
  exact fun full _ _ _ q _ hq _ => (full q).mpr hq

/-- The compact levels attained by a packet of bidegrees. -/
def report_levels (Q : X → X → Prop) (e o : X) (S : X × X → Prop) (l : X) :=
  ∃ p, S p ∧ report_fiber Q e o l p

/-- The union of the fibers over the attained levels. -/
def report_completion (Q : X → X → Prop) (e o : X) (S : X × X → Prop) (p : X × X) :=
  ∃ l, report_levels Q e o S l ∧ report_fiber Q e o l p

def report_band_closed (Q : X → X → Prop) (e o : X) (S : X × X → Prop) :=
  ∀ l, report_levels Q e o S l → ∀ p, report_fiber Q e o l p → S p

/-- #300. Completion contains the packet, preserves its precise level image,
    is closed, and lies in every closed extension. This also covers the empty
    packet. Uniqueness of the sum up to rows suffices without axis pinning. -/
theorem report_band_completion (w : rw_marked Q e o f M D P)
    (counts : ∀ p, S p → rc_count Q e o p.1 ∧ rc_count Q e o p.2) :
    (∀ p, S p → report_completion Q e o S p) ∧
    (∀ l, report_levels Q e o (report_completion Q e o S) l ↔ report_levels Q e o S l) ∧
    report_band_closed Q e o (report_completion Q e o S) ∧
    ∀ T, report_band_closed Q e o T → (∀ p, S p → T p) →
      ∀ p, report_completion Q e o S p → T p := by
  have g := an_group w
  have sub : ∀ p, S p → report_completion Q e o S p := by
    intro p hp
    obtain ⟨a,b⟩ := counts p hp
    obtain ⟨l,s⟩ := g.reversible.toProbeSum.total p.1 p.2
    have h : report_fiber Q e o l p := ⟨a,b,s⟩
    exact ⟨l,⟨p,hp,h⟩,h⟩
  have levels : ∀ l, report_levels Q e o (report_completion Q e o S) l ↔ report_levels Q e o S l := by
    intro l
    constructor
    · rintro ⟨p,⟨m,⟨q,hq,a,b,s⟩,_,_,pm⟩,_,_,pl⟩
      exact ⟨q,hq,a,b,(ag_rows w am_refl am_refl (g.single pm pl)).mp s⟩
    rintro ⟨p,hp,fiber⟩
    exact ⟨p,sub p hp,fiber⟩
  refine ⟨sub,levels,fun l hl p hp => ⟨l,(levels l).mp hl,hp⟩,?_⟩
  rintro T closed extendsS p ⟨l,⟨q,hq,fiber⟩,hp⟩
  exact closed l ⟨q,extendsS q hq,fiber⟩ p hp

#print axioms report_fiber
#print axioms report_band_cell
#print axioms report_fiber_nonempty
#print axioms report_fiberwise
#print axioms report_count_cases
#print axioms report_permutation
#print axioms report_band_swap
#print axioms report_fiberwise_permutations
#print axioms report_levels
#print axioms report_completion
#print axioms report_band_closed
#print axioms report_band_completion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
