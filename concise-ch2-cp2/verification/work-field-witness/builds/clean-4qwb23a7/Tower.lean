import Coding
import CanonicalCode

/- A stage retains the readings of all earlier codes. A request numbered n
   adjoins a square root of one plus the square of the value of code n. -/
set_option autoImplicit false
set_option genInjectivity false
namespace Concise.FieldModel
open Base

structure Level where
  F : Type
  field : Base F
  roots : @Roots F field
  listing : Listing F

instance (L : Level) : Base L.F := L.field
instance (L : Level) : Roots L.F := L.roots

def code (L : Level) (n : Nat) (x : L.F) : Nat := pair n (L.listing.encode x)
def index (k : Nat) := (split k).1

theorem index_code (L : Level) (n : Nat) (x : L.F) : index (code L n x) = n :=
  congrArg Prod.fst (split_pair n (L.listing.encode x))

theorem index_le (k : Nat) : index k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k h =>
    change (advance (split k)).1 ≤ k+1
    change (split k).1 ≤ k at h
    generalize split k = v at h ⊢
    rcases v with ⟨a,_|b⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ h

structure Stage where
  L : Level
  read : Nat → L.F

structure Tower where
  level : Nat → Stage
  emb : ∀ n, Emb (level n).L.F (level (n+1)).L.F
  home : ∀ n x, (level n).read (code (level n).L n x) = x
  past : ∀ n k, index k ≤ n → (level (n+1)).read k = (emb n).send ((level n).read k)
  adjoin : ∀ n, ∃ y, y * y = (emb n).send (𝟙 + (level n).read n * (level n).read n)

def Emb.ident {F : Type} [Base F] : Emb F F :=
  ⟨id,fun h => h,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

abbrev Grow := ∀ (L : Level) (x : L.F), (∀ a : L.F, a*a ≠ 𝟙 + x*x) → Step L.F x

def request (grow : Grow) (L : Level) (x : L.F) : Step L.F x :=
  match Roots.find (𝟙 + x*x) with
  | .inl y => ⟨L.F,L.field,L.roots,L.listing,Emb.ident,y.val,y.property⟩
  | .inr h => grow L x h.down

def initial (L : Level) : Stage := ⟨L,fun k => L.listing.decode (split k).2⟩

local instance {F : Type} [Base F] {x : F} (d : Step F x) : Base d.target := d.base

def extend (S : Stage) (n : Nat) (d : Step S.L.F (S.read n)) : Stage :=
  ⟨⟨d.target,d.base,d.roots,d.listing⟩, fun k =>
    if index k = n+1 then d.listing.decode (split k).2 else d.emb.send (S.read k)⟩

def stages (grow : Grow) (L : Level) : Nat → Stage
  | 0 => initial L
  | n+1 => let s := stages grow L n
           extend s n (request grow s.L (s.read n))

theorem extend_home (S : Stage) (n : Nat) (d : Step S.L.F (S.read n))
    (x : (extend S n d).L.F) :
    (extend S n d).read (code (extend S n d).L (n+1) x) = x := by
  change (if index (pair (n+1) (d.listing.encode x)) = n+1 then
      d.listing.decode (split (pair (n+1) (d.listing.encode x))).2
      else d.emb.send (S.read (pair (n+1) (d.listing.encode x)))) = x
  have hi : index (pair (n+1) (d.listing.encode x)) = n+1 := index_code (extend S n d).L (n+1) x
  rw [if_pos hi, split_pair]
  exact d.listing.back x

theorem extend_past (S : Stage) (n : Nat) (d : Step S.L.F (S.read n))
    (k : Nat) (h : index k ≤ n) :
    (extend S n d).read k = d.emb.send (S.read k) :=
  if_neg (show index k ≠ n+1 from fun eq => Nat.not_succ_le_self n (Nat.le_trans (Nat.le_of_eq eq.symm) h))

def build (grow : Grow) (L : Level) : Tower where
  level := stages grow L
  emb n := (request grow (stages grow L n).L ((stages grow L n).read n)).emb
  home n := by
    cases n with
    | zero =>
      intro x
      change L.listing.decode (split (pair 0 (L.listing.encode x))).2 = x
      rw [split_pair]
      exact L.listing.back x
    | succ n => exact extend_home (stages grow L n) n (request grow _ _)
  past n := extend_past (stages grow L n) n (request grow _ _)
  adjoin n := by
    let S := stages grow L n
    let d := request grow S.L (S.read n)
    exact ⟨d.witness,d.square⟩

#print axioms index_le
#print axioms build
end Concise.FieldModel
