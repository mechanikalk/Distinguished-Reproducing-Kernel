import ReturnContactLabCounter
import HamiltonTables

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab.Three
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {F : Type} [Skew F]




/-- Embed the two-dimensional growth example in the first two
coordinates, where both displacement and all old incidences agree. -/
theorem growing :
    ∃ (x y : Nat → Pt F) (S : Nat → Pt F → Prop),
      x 0 = po ∧ (∀ n, act shift (x n) (x (n+1))) ∧
      (∀ j n, x j = x n → j=n) ∧ (∀ j n, y j = y n → j=n) ∧
      (∀ j n, x j ≠ y n) ∧ (∀ j n, Q (x j) (y n) ↔ j=n+1) ∧
      (∀ n z, S n z ↔ ∃ j, j ≤ n ∧ (z=x j ∨ z=y j)) ∧
      ∀ n, (∀ z, S n z → S (n+1) z) ∧
        (∀ z, (S (n+1) z ∧ ¬ S n z) ↔ z=x (n+1) ∨ z=y (n+1)) ∧
        (∀ v w, S n v → S n w →
          ((S (n+1) v ∧ S (n+1) w ∧ Q v w) ↔
           (S n v ∧ S n w ∧ Q v w))) ∧
        ¬ S n (x (n+1)) ∧ S n (y n) ∧ Q (x (n+1)) (y n) := by
  have g : uc_base (TransverseLab.Q (F:=F)) TransverseLab.pe TransverseLab.po
      (TransverseLab.act TransverseLab.shift) := by
    refine ⟨TransverseLab.sym,TransverseLab.translated,?_,
      (rdr_geometry (cpx_read TransverseLab.contact_base)).2.1⟩
    intro x _ xx
    have eq : x.1+𝟭=x.1 := congrArg Prod.fst (show TransverseLab.shift x=x from xx)
    exact Skew.one_ne_zero (add_cancel (eq.trans (add0 _).symm))
  obtain ⟨x,y,S,start,step,xi,yi,dis,read,shape,advance⟩ := hqm_tables g
  let T (n : Nat) (z : Pt F) := S n (head z) ∧ include2 (head z)=z
  have inc (a b : TransverseLab.Pt F) : Q (include2 a) (include2 b) ↔ TransverseLab.Q a b :=
    ⟨fun q => (head_pair (include2 a) b).symm.trans q,
      fun q => (head_pair (include2 a) b).trans q⟩
  have keep (n : Nat) (z : Pt F) (h : T n z) : T (n+1) z :=
    ⟨(advance n).1 _ h.1,h.2⟩
  refine ⟨fun j => include2 (x j),fun j => include2 (y j),T,
    congrArg include2 start,fun n => congrArg include2 (show TransverseLab.shift (x n)=x (n+1) from step n),
    fun j n eq => xi _ _ (congrArg head eq),fun j n eq => yi _ _ (congrArg head eq),
    fun j n eq => dis _ _ (congrArg head eq),fun j n => (inc _ _).trans (read j n),?_,?_⟩
  · intro n z
    constructor
    · rintro ⟨s,hz⟩
      obtain ⟨j,le,eq|eq⟩ := (shape n _).mp s
      · exact ⟨j,le,.inl (hz.symm.trans (congrArg include2 eq))⟩
      exact ⟨j,le,.inr (hz.symm.trans (congrArg include2 eq))⟩
    rintro ⟨j,le,rfl|rfl⟩
    · exact ⟨(shape n (x j)).mpr ⟨j,le,.inl rfl⟩,rfl⟩
    exact ⟨(shape n (y j)).mpr ⟨j,le,.inr rfl⟩,rfl⟩
  intro n
  obtain ⟨_,new,_,fresh,old,hit⟩ := advance n
  refine ⟨keep n,?_,fun v w a b => ⟨fun h => ⟨a,b,h.2.2⟩,
    fun h => ⟨keep n v a,keep n w b,h.2.2⟩⟩,
    fun h => fresh h.1,⟨old,rfl⟩,(inc _ _).mpr hit⟩
  intro z
  constructor
  · rintro ⟨⟨s,hz⟩,off⟩
    rcases (new _).mp ⟨s,fun h => off ⟨h,hz⟩⟩ with a|a
    · exact .inl (hz.symm.trans (congrArg include2 a))
    exact .inr (hz.symm.trans (congrArg include2 a))
  rintro (rfl|rfl)
  · obtain ⟨s,h⟩ := (new (x (n+1))).mpr (.inl rfl)
    exact ⟨⟨s,rfl⟩,fun t => h t.1⟩
  obtain ⟨s,h⟩ := (new (y (n+1))).mpr (.inr rfl)
  exact ⟨⟨s,rfl⟩,fun t => h t.1⟩

/-- Two distinct contacts give identical empty transverse readings
after displacement. The third coordinate distinguishes the two rows. -/
theorem collision :
    ∃ x y u v : Pt F, Q x pe ∧ Q y pe ∧ act shift x u ∧ act shift y v ∧
      sx_quiet Q pf u ∧ sx_quiet Q pf v ∧ ¬ SameRow Q x y := by
  let x : Pt F := (-𝟭,𝟬,𝟬)
  let y : Pt F := (-𝟭,𝟬,𝟭)
  have live : (pf : Pt F) ≠ po :=
    fun eq => Skew.one_ne_zero (congrArg (fun p => p.2.1) eq)
  have off (z : Pt F) (b : z.2.1=𝟬) : sx_quiet Q pf z := by
    apply silent live
    rw [← h_sym z pf,h_f,b,cj0]
  exact ⟨x,y,shift x,shift y,h_e _,h_e _,rfl,rfl,off _ rfl,off _ rfl,
    fun eq => Skew.one_ne_zero (congrArg (fun p => p.2.2) (row_eq eq).symm)⟩

#print axioms growing
#print axioms collision
end Concise.TransverseLab.Three

