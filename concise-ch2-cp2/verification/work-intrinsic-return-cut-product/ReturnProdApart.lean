import ReturnProdWitness
import ReturnProdLogic
import ReturnProdInverse


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}



open NativeIncidencePlane (Numeral)

/-- Markov's principle restricted to increasing sequences of stable
    propositions. No decision procedure for a term is assumed. -/
def pm_monotone_search : Prop :=
  ∀ P : Nat → Prop, (∀ n m, n ≤ m → P n → P m) → (∀ n, ¬ ¬ P n → P n) →
    ¬ ¬ (∃ n, P n) → ∃ n, P n

/-- The reciprocals of the successive positive marks decrease and
    fall strictly below every positive scalar. The sequence is a
    relation, so we never have to choose infinitely many inverses. -/
theorem pm_apart_scale (s : Start Q e f o) (bd : hr_bounded Q e f) :
    ∃ A : Nat → X → Prop, lim_sequence A ∧
      (∀ n x, A n x → NormLess Q e o x) ∧
      (∀ n m x y, n ≤ m → A n x → A m y → NormBelow Q e f y x) ∧
      ∀ d, NormLess Q e o d → ∃ n x, A n x ∧ NormLess Q e x d := by
  have p := s.1.spine
  let A := fun (n : Nat) x => ∃ i, Numeral Q e f (n+1) i ∧ Times Q e f i x e
  have pos {n : Nat} {i : X} (ni : Numeral Q e f (n+1) i) : NormLess Q e o i :=
    (Temperature.index_order p s.from_contact (i:=0) (x:=o) p.origin ni).mpr (Nat.zero_lt_succ n)
  have seq : lim_sequence A := by
    intro n
    obtain ⟨i,ni,mi,only⟩ := Temperature.index_value p (n+1)
    obtain ⟨x,_,ix,pin⟩ := p.divide_left mi.radial (lub_live s (pos ni)) (adjoint_unit p).1
    refine ⟨x,⟨i,ni,ix⟩,?_⟩
    rintro y ⟨j,nj,jy⟩
    exact pin y (only j nj ▸ jy)
  have down : ∀ n m x y, n ≤ m → A n x → A m y → NormBelow Q e f y x := by
    rintro _ _ _ _ le ⟨_,ni,ix⟩ ⟨_,mj,jy⟩
    exact (lub_inv_le s (pos ni) (pos mj) ix jy).mp
      (Temperature.index_le p s.from_contact ni mj (Nat.succ_le_succ le))
  refine ⟨A,seq,fun _ _ ⟨_,ni,ix⟩ => lub_pos_inv s (pos ni) ix,down,?_⟩
  intro d od
  obtain ⟨t,_,_,dt,td,_⟩ :=
    p.two_sided_inverse (mc_right s (adjoint_zero p) (lub_le s od)).1 (lub_live s od)
  have ot := lub_pos_inv s od dt
  obtain ⟨i,mi,ti⟩ := mc_mark_above s bd (mc_right s (adjoint_zero p) (lub_le s ot))
  have num : ∃ n, Numeral Q e f n i := by
    apply mi (fun z => ∃ n, Numeral Q e f n z) (fun _ hz => ⟨0,hz⟩)
    rintro a b ⟨n,na⟩ step
    exact ⟨n+1,a,na,(p.incidence.projective_plus p.moves _ _ _).mp step⟩
  obtain ⟨n,ni⟩ := num
  obtain ⟨x,ax,_⟩ := seq n
  obtain ⟨j,nj,jx⟩ := ax
  have ij := Temperature.index_le p s.from_contact ni nj (Nat.le_succ n)
  exact ⟨n,x,⟨j,nj,jx⟩,(lub_inv_lt s ot (pos nj) td jx).mp
    (norm_strict_left p s.from_contact ti ij)⟩

/-- A positive member of the hull of the permitted reciprocals
    forces some finite stage to be permitted. If that stage failed,
    its value would bound both zero and all permitted reciprocals. -/
theorem pm_live_cost (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∀ U, mc_pos Q e f o U → ¬ ¬ pm_live Q e o U → pm_live Q e o U) ↔
      pm_monotone_search := by
  have p := s.1.spine
  have fo := adjoint_zero p
  obtain ⟨A,seq,pos,down,small⟩ := pm_apart_scale s bd
  have fixed (n x) (ax : A n x) := mc_right s fo (lub_le s (pos n x ax))
  constructor
  · intro recover P mono stable possible
    let D := fun x => x=o ∨ ∃ n, P n ∧ A n x
    have fx : ∀ x, D x → Adjoint Q e f x x := by
      rintro x (rfl|⟨n,_,ax⟩)
      · exact fo
      exact fixed n x ax
    obtain ⟨a,aa,_⟩ := seq 0
    have bound : lub_upper Q e f D a := by
      refine ⟨fixed 0 a aa,?_⟩
      rintro x (rfl|⟨n,_,ax⟩)
      · exact lub_le s (pos 0 a aa)
      exact down 0 n a x (Nat.zero_le n) aa ax
    have z : D o := .inl rfl
    have valid : mc_pos Q e f o (mc_hull Q e f D) :=
      ⟨mc_close s fx ⟨o,z⟩ ⟨a,bound⟩,mc_in fo z⟩
    have live : ¬ ¬ pm_live Q e o (mc_hull Q e f D) := by
      intro no
      apply possible
      rintro ⟨n,pn⟩
      obtain ⟨x,ax,_⟩ := seq n
      exact no ⟨x,mc_in (fixed n x ax) (.inr ⟨n,pn,ax⟩),pos n x ax⟩
    obtain ⟨d,hd,od⟩ := recover _ valid live
    obtain ⟨n,x,ax,xd⟩ := small d od
    refine ⟨n,stable n ?_⟩
    intro miss
    apply lub_absurd s xd
    apply hd.2 x
    refine ⟨fixed n x ax,?_⟩
    rintro y (rfl|⟨m,pm,ay⟩)
    · exact lub_le s (pos n x ax)
    rcases Nat.le_total n m with nm|mn
    · exact down n m x y nm ax ay
    exact False.elim (miss (mono m n mn pm))
  intro search U u nn
  let P := fun n => ∃ x, A n x ∧ U x
  have mono : ∀ n m, n ≤ m → P n → P m := by
    rintro n m nm ⟨x,ax,ux⟩
    obtain ⟨y,ay,_⟩ := seq m
    exact ⟨y,ay,mc_down s u.1 ux (down n m x y nm ax ay)⟩
  have stable : ∀ n, ¬ ¬ P n → P n := by
    intro n possible
    obtain ⟨x,ax,only⟩ := seq n
    refine ⟨x,ax,pm_member_stable h s u.1 (fixed n x ax) ?_⟩
    intro no
    exact possible (fun ⟨y,ay,uy⟩ => no (only y ay ▸ uy))
  have possible : ¬ ¬ (∃ n, P n) := by
    intro no
    apply nn
    rintro ⟨d,ud,od⟩
    obtain ⟨n,x,ax,xd⟩ := small d od
    exact no ⟨n,x,ax,mc_down s u.1 ud (lub_le s xd)⟩
  obtain ⟨n,x,ax,ux⟩ := search P mono stable possible
  exact ⟨x,ux,pos n x ax⟩

/-- For an arbitrary predicate, the same principle supplies a finite
    bound within which failure everywhere is impossible. It need not
    decide the individual cases inside the bound. -/
theorem pm_search_iff : pm_monotone_search ↔
    ∀ P : Nat → Prop, ¬ ¬ (∃ n, P n) → ∃ n, ¬ ¬ (∃ i, i ≤ n ∧ P i) := by
  constructor
  · intro search P possible
    apply search (fun n => ¬ ¬ (∃ i, i ≤ n ∧ P i))
    · intro n m nm yes no
      exact yes (fun ⟨i,le,pi⟩ => no ⟨i,Nat.le_trans le nm,pi⟩)
    · exact fun _ nn no => nn (fun yes => yes no)
    intro no
    exact possible (fun ⟨n,pn⟩ => no ⟨n,fun miss => miss ⟨n,Nat.le_refl n,pn⟩⟩)
  intro search P mono stable possible
  obtain ⟨n,yes⟩ := search P possible
  exact ⟨n,stable n (fun no => yes (fun ⟨i,le,pi⟩ => no (mono i n le pi)))⟩

/-- The exact cost of asking for inversion merely from inequality
    to the zero cut, instead of supplying a positive member. -/
theorem pm_inverse_cost (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∀ U, mc_pos Q e f o U → ¬ (∀ x, U x ↔ mc_point Q e f o x) →
      ∃ V, mc_pos Q e f o V ∧ ∀ z, pm_mul Q e f o U V z ↔ mc_point Q e f e z) ↔
    pm_monotone_search := by
  apply Iff.trans _ (pm_live_cost h s bd)
  constructor
  · intro inv U u nn
    obtain ⟨V,v,eq⟩ := inv U u (fun zero => nn ((pm_zero_iff h s u).mp zero))
    exact pm_witness s u v ((eq e).mpr (norm_refl s.1.spine (adjoint_unit s.1.spine).1))
  intro recover U u ne
  have live := recover U u (fun no => ne ((pm_zero_iff h s u).mpr no))
  obtain ⟨V,v,_,eq⟩ := pm_inverse h s bd u live
  exact ⟨V,v,eq⟩

#print axioms pm_monotone_search
#print axioms pm_apart_scale
#print axioms pm_live_cost
#print axioms pm_search_iff
#print axioms pm_inverse_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
