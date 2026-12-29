# 第79批精确本地复用

原习题36.3及配答全部真实概率数学结论，与既有第34章练习34.4已验Lean声明逐字同义：严谨非确定Bernoulli项比值exp(s)/(1−λ+λexp(s))²，实际分母凸组合上下界，通过s正负分别比较得到exp(−|s|)≤比≤exp(|s|)，包含确定项的无除法方差界及可数可和参数求和界，实际中心累积函数二阶量同界。原35批已核实实际声明，故标本地精确复用，不重复计新的证明或声明。

- 原题：books/mathematical-optical-coherence/36_tilted_lattice_saddlepoint_and_precise_tail_asymptotics.md，149–153行。
- 配答：books/mathematical-optical-coherence/SOLUTIONS.md，1763–1771行。
- 复用稳定锚：h-5de120972345cba4。
- 原声明来源：MathLibrary.OpticalCoherence.CountableBernoulliTiltVariance（5个直接对应声明）。
- 不新增Lean模块或锚；新增数学对象0，本地精确题解复用1。
