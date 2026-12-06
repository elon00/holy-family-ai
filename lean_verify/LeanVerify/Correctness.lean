import LeanVerify.Security
namespace LeanVerify
theorem holy_family_ai_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : holy_family_aiMint st amt val = some st') :
    st'.totalSupply <= holy_family_aiMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold holy_family_aiMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem holy_family_ai_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : holy_family_aiMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold holy_family_aiMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
