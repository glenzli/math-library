# Approximation Theory — Ch80 Exercise 2 extended nonnegative fractional sums and actual subset product tail

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Exercise L97–101 / answer L4527–4540, anchors h-82f83ffd30a38cdd / h-9eb40ef9f71f3970.

习题80.2全配答：实非负二项/有限和、扩展非负真实无穷和含∞的分数幂不等式，λ=1 精确等式；原生真实 S/T 经非空子集精确展开并逐项控制，严格证明 T≤p^{-2λs_*}S。 二项分数幂次可加性在实非负项及零项上由已验收 Mathlib 不等式；有限和用已严格验收逐项归纳证明，任意扩展非负序列的 ENNReal 真无穷和经已严格验收有限和与单调极限证明，允许右端为∞而不需要可和性假设，λ=1 为精确等式。对真实 lFracS / lFracT 采用原 ζ 定义 A_j 和已验收实际非零及整除频率总和对应的乘积等式；对真实有限 powerset 删除空子集，严格展开 (∏ (1+f))-1，利用 rpow_sum 正底数定理证明每个乘积准确因式分解为 (∏ A_j) p^{-2λ∑s_j}，无代理项。真实 A_j 非负来自穿孔逆权重和；任一非空子集的实际光滑度和≥s_*，故各项的幂界可比较，按有限非空子集求和提出共同因子，得到真实 T≤p^{-2λs_*}S。S,T 采用原章条件 p>0,d>0, s_i>1/2, λ>1/(2s_*)；更强的子集界无需 λ≤1。
