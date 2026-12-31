# Approximation theory — Ch.76 actual squared-weight variance convolution and complete Exercise1

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete source19–26 and paired Exercise1 111–115, answer4259–4268.

- 19–26 theorem h-a0a393001f47fefb: 真实公共网格合并权重平方和wS_{d,L}，真实总最小层q节点数m=2^q b，逐实际节点平方2^(−2q)c²，分层求和为Σ2^(−q)b_{d,q}c²_{d,L−q}，反向指标双射后准确2^(−L)Σ2^t b_{d,L−t}c²_{d,t}，scaled恒等式。 复用实际最小层唯一权重、真实分层公共网格并和互斥计数，逐层精确平方并合、q↔L−q，归一因子逐项证明；不借用目标等式。
- 111–115 exercise h-051d54c4f546e4bf: 完整配答1：真实共同节点一份实中心独立L²噪声、原规则与实际误差恒等式、实际概率均值与方差总和，等方差σ²wS，不等方差上界，依真实分层计数与逐点权重平方推出两个有限平方卷积。 联结已验真实概率测度/独立⇒不相关和有限协方差公式，再证明新的真实平方和分层；配答4259–4268每项精确。
