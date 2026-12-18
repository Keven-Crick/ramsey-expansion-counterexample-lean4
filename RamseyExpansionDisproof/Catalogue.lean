module
public import RamseyExpansionDisproof.Solution
/-! A finite list of all minimal forbidden tables, with labelled copies retained. -/
@[expose] public section
namespace TwoTrees
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
noncomputable section
variable {n : Nat} {A B : Obj}

def vectors {α : Type} (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => xs.flatMap fun x => (vectors xs k).map (fun f => Fin.cases x f)
private theorem enum {α : Type} (xs : List α) (h : ∀ x, x ∈ xs) (f : Fin n → α) :
    f ∈ vectors xs n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0,h _,List.mem_map.mpr ⟨_,ih (fun i => f i.succ),?_⟩⟩
    funext i; cases i using Fin.cases <;> simp

abbrev Table (n : Nat) := Fin n → Fin n → Fin n → Fin n → Bool
abbrev labelled (c : Word n) (R : Table n) : Obj :=
  ⟨Fin n,List.finRange n,List.mem_finRange,c,fun i j k l => R i j k l = true⟩
def tables (n : Nat) := vectors (vectors (vectors (vectors [false,true] n) n) n) n
private theorem allTables (r : Table n) : r ∈ tables n :=
  enum _ (enum _ (enum _ (enum _ (by intro b; cases b <;> simp)))) r

instance canRule (c : Word n) (R : Table n) (a b d e f g : Fin n) :
    Decidable (Rule (labelled c R) a b d e f g) := by
  unfold Rule Fork Pair
  dsimp only [labelled]
  infer_instance
instance canGood (c : Word n) (R : Table n) (s : List (Fin n)) :
    Decidable (Good (labelled c R) s) := by
  unfold Good
  infer_instance
/-- A Boolean test on the full labelled table and its one-vertex deletions. -/
def test (c : Word n) (R : Table n) : Bool :=
  decide (¬ Good (labelled c R) (List.finRange n) ∧
    ∀ i ∈ List.finRange n, Good (labelled c R) ((List.finRange n).erase i))
theorem testSpec (c : Word n) (R : Table n) (h : n ≤ 6) :
    test c R = true ↔ Minimal (labelled c R) (List.finRange n) := by
  rw [test,decide_eq_true_eq, deletionTest]
  exact ⟨fun x => ⟨List.nodup_finRange n,by simpa using h,x⟩, fun x => x.2.2⟩

/-- All minimal forbidden labelled tables on zero through six vertices. -/
def basis : List Obj := (List.range 7).flatMap fun n =>
  (words n).flatMap fun c => ((tables n).filter (test c)).map (labelled c)
private theorem basisMinimal (A : Obj) (h : A ∈ basis) : Minimal A A.all := by
  obtain ⟨n,hn,m⟩ := List.mem_flatMap.mp h
  obtain ⟨c,_,t⟩ := List.mem_flatMap.mp m
  obtain ⟨R,r,rfl⟩ := List.mem_map.mp t
  exact (testSpec c R (Nat.le_of_lt_succ (List.mem_range.mp hn))).mp (List.mem_filter.mp r).2

private theorem reflect (f : Emb A B) (a b c d e g : A.V) :
    Rule B (f a) (f b) (f c) (f d) (f e) (f g) ↔ Rule A a b c d e g := by
  have eq : ∀ x y, f x = f y ↔ x = y := fun _ _ => ⟨fun h => f.inj h,congrArg f.toFun⟩
  simp only [Rule,Pair,Fork,Ne,f.rel,f.col,eq]
private theorem pull (f : Emb A B) (s : List A.V) (t : List B.V)
    (h : ∀ a ∈ s, f a ∈ t) (g : Good B t) : Good A s :=
  fun a ha b hb c hc d hd e he u hu => (reflect f a b c d e u).mp
    (g _ (h a ha) _ (h b hb) _ (h c hc) _ (h d hd) _ (h e he) _ (h u hu))

private theorem witness (s : List A.V) (m : Minimal A s) :
    ∃ F ∈ basis, Nonempty (Emb F A) := by
  classical
  obtain ⟨h,nd⟩ := (exactBasis A s).2 m
  let c : Word s.length := fun i => A.red (s.get i)
  let R : Table s.length := fun i j k l => decide (A.R (s.get i) (s.get j) (s.get k) (s.get l))
  let F := labelled c R
  let f : Emb F A := ⟨s.get,fun i j e => Fin.ext ((List.Nodup.getElem_inj nd).mp e),
      fun _ => rfl,fun _ _ _ _ => (iff_of_eq (decide_eq_true_eq ..)).symm⟩
  have mn : Minimal F F.all := by
    constructor
    · intro g
      apply m.1; intro a ha b hb z hz d hd e he u hu
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hz
      obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hd
      obtain ⟨p,rfl⟩ := List.mem_iff_get.mp he
      obtain ⟨q,rfl⟩ := List.mem_iff_get.mp hu
      exact (reflect f i j k l p q).mpr
        (g _ (F.cover _) _ (F.cover _) _ (F.cover _) _ (F.cover _) _ (F.cover _) _ (F.cover _))
    · intro t _ lt
      apply pull f t (t.map s.get) (fun i hi => List.mem_map.mpr ⟨i,hi,rfl⟩)
      apply m.2
      · intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact List.get_mem _ _
      · rw [List.length_map]; change t.length < (List.finRange s.length).length at lt
        rwa [List.length_finRange] at lt
  refine ⟨F,?_,⟨f⟩⟩
  exact List.mem_flatMap.mpr ⟨s.length,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨c,memWords c,List.mem_map.mpr ⟨R,List.mem_filter.mpr
      ⟨allTables R,(testSpec c R h).mpr mn⟩,rfl⟩⟩⟩

/-- Every forbidden table is minimal. Every invalid structure contains one.
    Any embedding between forbidden tables is onto, hence an isomorphism. -/
theorem finiteBasis :
    (∀ F ∈ basis, Minimal F F.all) ∧
    (∀ A, K A ↔ ∀ F ∈ basis, ¬ Nonempty (Emb F A)) ∧
    (∀ F ∈ basis, ∀ G ∈ basis, ∀ f : Emb F G, ∀ y, ∃ x, f x = y) := by
  classical
  refine ⟨basisMinimal,?_,?_⟩
  · intro A
    constructor
    · rintro k F hf ⟨f⟩
      exact (basisMinimal F hf).1 (pull f F.all A.all (fun _ _ => A.cover _)
        (fun a _ b _ c _ d _ e _ g _ => k a b c d e g))
    · intro h a b c d e u
      have g : Good A A.all := by
        apply Classical.byContradiction; intro bad
        obtain ⟨s,_,_,m⟩ := (exactBasis A A.all).1.mp bad
        obtain ⟨F,r,w⟩ := witness s m
        exact h F r w
      exact g _ (A.cover a) _ (A.cover b) _ (A.cover c) _ (A.cover d) _ (A.cover e) _ (A.cover u)
  · intro F hf G hg f y
    apply Classical.byContradiction; intro miss
    have gg := ((deletionTest G G.all).mp (basisMinimal G hg)).2.2.2 y (G.cover y)
    apply (basisMinimal F hf).1
    exact pull f _ _ (fun x _ => (List.mem_erase_of_ne (show f x ≠ y from
      fun h => miss ⟨x,h⟩)).mpr (G.cover _)) gg
end
end TwoTrees
