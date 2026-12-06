import LeanVerify.Invariants
namespace LeanVerify
theorem holy_family_ai_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : holy_family_aiMint st amt val = none := by
  simp [holy_family_aiMint, hLock]

theorem holy_family_ai_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * holy_family_aiUnitCostWei) : holy_family_aiMint st amt val = none := by
  unfold holy_family_aiMint
  simp [Nat.not_le_of_lt hUnder]

theorem holy_family_ai_zero_owner_rejected (st : ContractState) :
    holy_family_aiAcceptOwner st 0 = none := by
  simp [holy_family_aiAcceptOwner]
end LeanVerify
