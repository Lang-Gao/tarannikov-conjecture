import Tarannikov.BranchCore

open Module
namespace Tarannikov.Branch
open Portrait

def twoL : F →ₗ[F] (Fin (2^1) → F → F) where
  toFun x _ y := x*y
  map_add' x z := by funext j y; simp [add_mul]
  map_smul' c x := by funext j y; simp [mul_assoc]

def twoS (j : Fin (2^1)) (y : F) := (j.val:F)*y

abbrev Triple := F × F × F
abbrev Pair := F × F

def leftTerm (x : Triple) (j : Fin (2^2)) : F :=
  if j.val = 2 then x.1+x.2.1 else if j.val = 3 then x.2.1 else x.1

def rightTerm (x : Triple) (j : Fin (2^2)) : F :=
  if j.val = 0 then x.2.1 else if j.val = 2 then x.1+x.2.2 else x.2.2

def fourL : Triple →ₗ[F] (Fin (2^2) → Pair → F) where
  toFun x j y := leftTerm x j*y.1 + rightTerm x j*y.2
  map_add' x z := by
    funext j y
    fin_cases j <;> norm_num [leftTerm,rightTerm] <;> ring
  map_smul' c x := by
    funext j y
    fin_cases j <;> norm_num [leftTerm,rightTerm] <;> ring

def fourS (j : Fin (2^2)) (y : Pair) : F :=
  if j.val = 0 then 0 else if j.val = 3 then y.1+y.2 else y.1

noncomputable section

def binary : Fan 1 F F where
  L := twoL
  shift := twoS
  dim := by simp
  base := by intros; simp [twoL]
  faithful := by
    intro x hx
    simpa [twoL] using hx 0 1
  distinguish := by
    intro j y z he
    simpa [twoL] using he 1
  sum := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
def quartet : Fan 2 Triple Pair where
  L := fourL
  shift := fourS
  dim := by simp [Triple,finrank_prod]
  base := by intros; simp [fourL]
  faithful := by
    rintro ⟨a,b,c⟩ h
    have h0 : a = 0 := by simpa [fourL,leftTerm] using h 0 (1,0)
    have h1 : b = 0 := by simpa [fourL,rightTerm] using h 0 (0,1)
    have h2 : c = 0 := by simpa [fourL,rightTerm] using h 1 (0,1)
    simp [h0,h1,h2]
  distinguish := by decide
  sum := by decide

#print axioms binary
#print axioms quartet

end
end Tarannikov.Branch
