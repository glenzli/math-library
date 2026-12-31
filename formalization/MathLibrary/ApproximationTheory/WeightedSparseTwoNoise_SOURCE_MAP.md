# Approximation theory — Ch.74 actual two-dimensional expanded noise and special combination

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source77–81; no additional exercise claimed.

- 77–81 theorem h-94d223dcf8c3a9e3: 真实共同网格同一点单值噪声和二维权重(1,a)，任意a>1、L≥0，实际每个真实张量Q噪声≤δ，实际展开的逐层差≤2δ，故真实观察规则误差≤δ(1+2J)；L=3,a=2时J=1，实际规则恰是Q3⊗Q0+Q1⊗Q1−Q1⊗Q0，组合噪声上界3δ。 复用已经严格核验的实际二维望远镜组合式、实际加权采样点网格和归一Q噪声；证明最大准许层、前层和初始层均是实际允许索引，三角不等式和有限和；严格验证数值floor和实际三项式。不计83行十点锐噪声或习题4。
