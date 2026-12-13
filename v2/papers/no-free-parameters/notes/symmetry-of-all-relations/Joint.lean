import AllRelations

/-!
A finite joint return. The return transformation itself calls the proposed
rule. It has no list of sites, chosen mass or reference product as a parameter.
The weighted formula below describes one class on which to solve the equations.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint

variable {X : Type}
abbrev Rule (X : Type) := Kernel X → Kernel X → Kernel X
abbrev Mass (X : Type) := X → Rat

structure Data (X : Type) where
  k : Kernel X
  mass : Mass X
  rule : Rule X

/-- Use the diagonal comparison to recognize a repeated site. -/
def tag (H : Kernel X) : Kernel X := fun x y => if H x y = H x x then 1 else 0

def Recognizes (H : Kernel X) := ∀ x y, H x y = H x x ↔ x = y

theorem recognizes_of_pairs {H : Kernel X} {L : Law X}
    (p : PairComplete L H) : Recognizes H := by
  intro x y
  constructor
  · intro h
    obtain ⟨g,b,_,e,f⟩ := (p x y x x).mp h
    exact b.inj (e.trans f.symm)
  · rintro rfl
    rfl

def insert (C : Rule X) (J : Kernel X) : Rule X := fun A B => C (C A J) B
def diagonal (J : Kernel X) (w : Mass X) : Kernel X := fun x y => w x * J x y
def observe (C : Rule X) (J : Kernel X) : Mass X := fun x => C J J x x

/-- Recompute K by its own product, the masses by composing their diagonal
table with the repeated-site test, and the entire binary operation by
inserting that test at the join. The outputs are simultaneous. -/
def rebuild (D : Data X) : Data X :=
  let J := tag D.k
  ⟨D.rule D.k D.k,
   fun x => D.rule (diagonal J D.mass) J x x,
   insert D.rule J⟩

def product (xs : List X) (w : Mass X) : Rule X :=
  fun A B x y => (xs.map (fun z => A x z * w z * B z y)).sum

def weighted (xs : List X) (H : Kernel X) (w : Mass X) : Data X :=
  ⟨H,w,product xs w⟩

/-- Each site occurs once. This fixes the indexing, leaving every mass open. -/
structure Enumeration (xs : List X) : Prop where
  once : xs.Nodup
  full : ∀ x, x ∈ xs

variable {xs : List X} {H : Kernel X}

private theorem off_sum {f : X → Rat} (h : ∀ z ∈ xs, f z = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,h x (by simp),Rat.zero_add]
    exact ih (fun z m => h z (by simp [m]))

private theorem one_sum {f : X → Rat} {y : X} (nd : xs.Nodup) (mem : y ∈ xs)
    (off : ∀ z, z ≠ y → f z = 0) : (xs.map f).sum = f y := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨n,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons]
    by_cases eq : x = y
    · subst x
      rw [off_sum (xs := xs) (f := f) (fun z m => off z (fun e => n (e ▸ m))),Rat.add_zero]
    · rw [off x eq,Rat.zero_add]
      exact ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

theorem right_tag (enum : Enumeration xs) (r : Recognizes H)
    (w : Mass X) (A : Kernel X) (x y : X) :
    product xs w A (tag H) x y = A x y * w y := by
  unfold product
  rw [one_sum enum.once (enum.full y)]
  · simp [tag]
  · intro z ne
    simp [tag,show H z y ≠ H z z from fun h => ne ((r z y).mp h)]

theorem left_tag (enum : Enumeration xs) (r : Recognizes H)
    (w : Mass X) (A : Kernel X) (x y : X) :
    product xs w (tag H) A x y = w x * A x y := by
  unfold product
  rw [one_sum enum.once (enum.full x)]
  · simp [tag]
  · intro z ne
    simp [tag,show H x z ≠ H x x from fun h => ne ((r x z).mp h).symm]

theorem observe_product (enum : Enumeration xs) (r : Recognizes H) (w : Mass X) :
    observe (product xs w) (tag H) = w := by
  funext x
  unfold observe
  rw [right_tag enum r]
  simp [tag]

theorem rebuild_rule (enum : Enumeration xs) (r : Recognizes H) (w : Mass X) :
    insert (product xs w) (tag H) = product xs (fun x => w x * w x) := by
  funext A B x y
  have eq : product xs w A (tag H) = fun i j => A i j * w j :=
    funext fun i => funext fun j => right_tag enum r w A i j
  unfold insert
  rw [eq]
  simp only [product,Rat.mul_assoc]

theorem rebuild_mass (enum : Enumeration xs) (r : Recognizes H) (w : Mass X) :
    (rebuild (weighted xs H w)).mass = fun x => w x * w x := by
  funext x
  change product xs w (diagonal (tag H) w) (tag H) x x = _
  rw [right_tag enum r]
  simp [diagonal,tag]

theorem mass_from_rebuilt_rule (enum : Enumeration xs) (r : Recognizes H) (w : Mass X) :
    (rebuild (weighted xs H w)).mass = observe (rebuild (weighted xs H w)).rule (tag H) := by
  rw [rebuild_mass enum r]
  change _ = observe (insert (product xs w) (tag H)) (tag H)
  rw [rebuild_rule enum r,observe_product enum r]

theorem positive_fixed (w : Mass X) (pos : ∀ x, 0 < w x) :
    (fun x => w x * w x) = w ↔ w = fun _ => 1 := by
  constructor
  · intro h
    funext x
    have hx := congrFun h x
    have hp := pos x
    change w x * w x = w x at hx
    change w x = 1
    grind only
  · rintro rfl
    funext x
    exact Rat.one_mul _

theorem rule_fixed_iff (enum : Enumeration xs) (r : Recognizes H)
    (w : Mass X) (pos : ∀ x, 0 < w x) :
    insert (product xs w) (tag H) = product xs w ↔ w = fun _ => 1 := by
  rw [rebuild_rule enum r,← positive_fixed w pos]
  constructor
  · intro h
    simpa only [observe_product enum r] using congrArg (fun C => observe C (tag H)) h
  · exact congrArg (product xs)

theorem joint_iff (enum : Enumeration xs) (r : Recognizes H)
    (w : Mass X) (pos : ∀ x, 0 < w x) :
    rebuild (weighted xs H w) = weighted xs H w ↔
      w = (fun _ => 1) ∧ square xs H = H := by
  have cut : product xs (fun _ => 1) H H = square xs H := by
    funext x y
    simp [product,square]
  constructor
  · intro h
    have eq := (rule_fixed_iff enum r w pos).mp (congrArg Data.rule h)
    subst w
    refine ⟨rfl,?_⟩
    have sq : product xs (fun _ => 1) H H = H := congrArg Data.k h
    exact cut.symm.trans sq
  · rintro ⟨rfl,sq⟩
    have he : product xs (fun _ => 1) H H = H := cut.trans sq
    have hm := rebuild_mass enum r (fun _ => 1)
    have hc := rebuild_rule enum r (fun _ => 1)
    change (fun x => product xs (fun _ => 1) (diagonal (tag H) (fun _ => 1))
      (tag H) x x) = _ at hm
    change Data.mk (product xs (fun _ => 1) H H)
      (fun x => product xs (fun _ => 1) (diagonal (tag H) (fun _ => 1)) (tag H) x x)
      (insert (product xs (fun _ => 1)) (tag H)) = _
    rw [he,hm,hc]
    simp [weighted]

private theorem sum_add (xs : List X) (f g : X → Rat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => exact (Rat.add_zero _).symm
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

private theorem commute (xs ys : List X) (f : X → X → Rat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    symm
    exact off_sum (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (sum_add ys (f x) (fun y => (xs.map (fun t => f t y)).sum)).symm

/-- No ordering of the sites is visible to the return law. -/
theorem change_variables (enum : Enumeration xs) {g : X → X} (p : Perm g) (f : X → Rat) :
    (xs.map (fun x => f (g x))).sum = (xs.map f).sum := by
  classical
  let term := fun x y => if g x = y then f y else 0
  have row (x : X) : (xs.map (term x)).sum = f (g x) := by
    rw [one_sum enum.once (enum.full (g x))]
    · simp [term]
    · intro z ne
      simp [term,Ne.symm ne]
  have col (y : X) : (xs.map (fun x => term x y)).sum = f y := by
    obtain ⟨x,rfl⟩ := p.onto y
    rw [one_sum enum.once (enum.full x)]
    · simp [term]
    · intro z ne
      simp [term,show g z ≠ g x from fun h => ne (p.inj h)]
  simpa only [row,col] using commute xs xs term

def pull (g : X → X) (A : Kernel X) : Kernel X := fun x y => A (g x) (g y)

theorem natural_product (enum : Enumeration xs) {g : X → X} (p : Perm g)
    (w : Mass X) (pres : ∀ x, w (g x) = w x) (A B : Kernel X) :
    pull g (product xs w A B) = product xs w (pull g A) (pull g B) := by
  funext x y
  have h := change_variables enum p (fun z => A (g x) z * w z * B z (g y))
  simp only [pres] at h
  exact h.symm

#print axioms change_variables
#print axioms natural_product
#print axioms recognizes_of_pairs
#print axioms right_tag
#print axioms left_tag
#print axioms observe_product
#print axioms rebuild_rule
#print axioms rebuild_mass
#print axioms mass_from_rebuilt_rule
#print axioms positive_fixed
#print axioms rule_fixed_iff
#print axioms joint_iff
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
