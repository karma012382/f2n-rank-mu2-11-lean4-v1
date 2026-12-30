import Mu2Rank11.Dual19
noncomputable section
open Module LinearMap Finset
open scoped BigOperators Classical
set_option linter.unusedSectionVars false
namespace Mu2Rank11
set_option maxHeartbeats 1500000
variable {V I : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype I]

def parity (a : V →ₗ[F] I → F) : V →ₗ[F] F := ∑ i, (proj i).comp a
lemma par (a : V →ₗ[F] I → F) (x : V) : parity a x = (w (a x) : F) := by
  simp [parity,wparity,LinearMap.sum_apply]

end Mu2Rank11
