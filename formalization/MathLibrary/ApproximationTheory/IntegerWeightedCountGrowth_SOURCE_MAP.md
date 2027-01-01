# Approximation theory — Ch.77 weighted count one-dimensional case and uniform upper bound

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete line 75 only; lines 65–73 not claimed.

- 75 theorem h-b03b00a5b8ad7468: 真实一维互素权重必为1，零层b=1且正层b=1/2，得到精确K=1/2渐近；任意正整数权重的真实b满足全预算统一多项式增长上界，常数可取1。 对一维实际Finset.gcd单元证明w=1，真实加权等式层索引为唯一j=q，从实际pHNorm得准确值，实际归一极限及渐近等价。任意d>0时实际每层坐标≤q；投影到前d−1个坐标的Fin(q+1)值构成真实有限单射，因加权代价相等且末坐标权重正唯一确定末坐标。故真实层指标基数≤(q+1)^{d−1}。实际每项归一节点积介于0和1，真实b≤该基数，证明原文全q增长界；不需要互素。仅登记L75的独立一维与统一增长界结论，L65–73的高维部分分式/余项渐近仍未完成，不声称其已证明。
