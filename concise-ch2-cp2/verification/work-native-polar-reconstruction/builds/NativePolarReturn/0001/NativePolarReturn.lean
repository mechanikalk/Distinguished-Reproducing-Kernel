import NativePolarHistory
import NativePolarOrientation

/-! Start with the relation alone, or start with a pair of outputs.
In either case every later adjacent pair passes the same tests and
recovers the same relation, even when the signs vary freely. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
variable {X I : Type} {Q : X → X → Prop} {k j : X → X → X}
  {b : Nat → Bool} {s t : Bool} {p : Nat → PointState X I} {cells : I → X → X}

theorem Compatible.start (h : Compatible Q) (cells : I → X → X) (s t : Bool) :
    ∃ k j p, Runs k j cells Q fullBits s t p := by
  obtain ⟨l⟩ := (compatible_iff _).mp h
  obtain ⟨e,f,hf,_⟩ := l.witness.mp witness_two
  let a : PointState X I := ⟨e,f,cells⟩
  have ha : Ready Q a := hf
  obtain ⟨k,hk,_⟩ := orbit_step l a ha 0 s
  obtain ⟨j,hj,_⟩ := orbit_step l a ha 1 t
  refine ⟨k,j,orbit l a ha,(realization l).mpr ⟨rfl,fun _ => rfl⟩,(calibrates_iff l).mpr hf,
    fun _ _ => rfl,hk,hj,fun n => ?_⟩
  obtain ⟨w,hw,_⟩ := orbit_step l a ha n true
  exact ⟨true,w,hw⟩

theorem Runs.observed (h : Runs k j cells Q b s t p) :
    Recognizes k j ∧ Incidence k=Q ∧ Incidence j=Q ∧
    (Negative k ↔ s=false) ∧ (Negative j ↔ t=false) ∧
    (∀ a, Axis k a ↔ a=(p 0).e) ∧ (∀ f, Partner k j f ↔ f=(p 0).f) ∧
    (∀ x y, RebuildTurn k j x y ↔ Turn Q (p 0).e (p 0).f x y) ∧
    ∀ g x y z, Rebuild k j g x y z ↔ SignedVolume Q (p 0).e (p 0).f g x y z := by
  obtain ⟨l⟩ := (compatible_iff _).mp h.compatible
  obtain ⟨hs,ht,hk,hj,hr⟩ := blind_pair l h.2.2.2.1 h.2.2.2.2.1
  exact ⟨(recognizes_iff _ _).mpr h.fits.checks,hk,hj,hs,ht,hr⟩

theorem return_iff (Q : X → X → Prop) :
    Compatible Q ↔ ∃ k j, Recognizes k j ∧ Incidence k=Q := by
  constructor
  · intro h
    obtain ⟨k,j,_,hp⟩ := h.start (fun (_ : Unit) x => x) true false
    exact ⟨k,j,hp.observed.1,hp.observed.2.1⟩
  · rintro ⟨k,j,h,rfl⟩
    exact compatible_pair h

theorem Runs.orbit_eq (h : Runs k j cells Q b s t p) (l : Relabel (@orthogonal 2) Q)
    (hr : Ready Q (p 0)) (n : Nat) : p n=orbit l (p 0) hr n :=
  state_eq_of_same (history_unique l (p 0) hr p ⟨rfl,rfl,fun _ _ => rfl⟩ h.2.2.2.2.2 n)

theorem Runs.period (h : Runs k j cells Q b s t p) (n : Nat) :
    p (n+4)=p n ∧ p (n+1)≠p n ∧ p (n+2)≠p n ∧ p (n+3)≠p n := by
  obtain ⟨l⟩ := (compatible_iff _).mp h.compatible
  have hr : Ready Q (p 0) := h.2.2.2.1.1
  rw [h.orbit_eq l hr (n+4),h.orbit_eq l hr (n+3),h.orbit_eq l hr (n+2),
    h.orbit_eq l hr (n+1),h.orbit_eq l hr n]
  have back {a b : PointState X I} (eq : a=b) : SameState a b := by
    subst a
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  obtain ⟨ha,hb,hc⟩ := orbit_short l _ hr n
  exact ⟨state_eq_of_same (orbit_four l _ hr n),fun e => ha (back e),fun e => hb (back e),
    fun e => hc (back e)⟩

theorem Runs.later (h : Runs k j cells Q b s t p) (n : Nat) (a g : Bool) :
    ∃ u v, Runs u v (p n).cell Q b a g (fun m => p (n+m)) ∧
      Recognizes u v ∧ Incidence u=Q ∧ Incidence v=Q := by
  obtain ⟨l⟩ := (compatible_iff _).mp h.compatible
  have hr : Ready Q (p 0) := h.2.2.2.1.1
  obtain ⟨u,hu,_⟩ := orbit_step l _ hr n a
  obtain ⟨v,hv,_⟩ := orbit_step l _ hr (n+1) g
  rw [← h.orbit_eq l hr n,← h.orbit_eq l hr (n+1)] at hu
  rw [← h.orbit_eq l hr (n+1),← h.orbit_eq l hr (n+2)] at hv
  have hp : Runs u v (p n).cell Q b a g (fun m => p (n+m)) :=
    ⟨h.1,(calibrates_iff l).mpr hu.1,fun _ _ => rfl,hu,hv,fun m => h.2.2.2.2.2 (n+m)⟩
  exact ⟨u,v,hp,hp.observed.1,hp.observed.2.1,hp.observed.2.2.1⟩

#print axioms return_iff
#print axioms Runs.later
#print axioms Runs.period
end Concise.NativeIncidenceDiagram
