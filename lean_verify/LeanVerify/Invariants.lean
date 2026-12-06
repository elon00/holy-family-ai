import LeanVerify.Transitions
namespace LeanVerify
def holy_family_aiSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= holy_family_aiMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
