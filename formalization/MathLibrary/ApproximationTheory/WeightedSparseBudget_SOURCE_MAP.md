# Approximation theory — Ch.74 actual finite budget and sharp merged certificate

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source95; no paired exercise claimed.

- 95–95 theorem h-4e0bf71b92fa7b73: C₁,C₂只依赖固定数学参数且严格为正，实际共同加权网格点数pN为差层精确计数、随层级非减；临界权重1的实际轴张量提供2^L≤pN且零层一点，故正预算所有可行整数层有限非空（零预算无解），原综合证书和真实共享节点权重绝对和替换成的锐证书均有全可行最小层。真实合并噪声达到δΣ|aₓ|，锐证书总误差上界且不大于原证书。 真实wGrid与已验aGrid桥，真实差层计数/单调，实际临界轴张量基数2^L保证不截漏可行层，用有限集最小值证明证书选层；实际符号噪声达到和真实积分偏差三角不等式，替换严谨且仅针对固定规则证书，不声称所有算法minimax。仅计95行。
