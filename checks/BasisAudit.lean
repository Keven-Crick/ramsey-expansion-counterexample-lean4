module
import RamseyExpansionDisproof.Catalogue
open TwoTrees
#print axioms TwoTrees.testSpec
#print axioms TwoTrees.finiteBasis

-- A true loop obstructs a singleton. On two red points the empty table
-- violates totality. A red and a blue point permit the empty table.
example : test (n := 1) (fun _ => false) (fun _ _ _ _ => true) = true := by decide
example : test (n := 1) (fun _ => false) (fun _ _ _ _ => false) = false := by decide
example : test (n := 2) (fun _ => true) (fun _ _ _ _ => false) = true := by decide
example : test (n := 2) (fun i => i == 0) (fun _ _ _ _ => false) = false := by decide
