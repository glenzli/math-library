# Approximation theory — Ch.77 integer weighted coefficient generating series

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 24–29 only.

- 24–29 theorem h-04f045c04aba163d: 真实加权残余预算系数的形式幂级数等于(1−X)逆元乘全部坐标因子(1−X^{w_i})/(1−X^{w_i}/2)，任意正整数权重。 直接使用前段已验真实iCoeff/iIndex和一维gV。Mathlib真实PowerSeries.expand给各坐标权重倍数处的系数gV，非倍数处恰零。有限乘积的finsupp反对角卷积去掉含非整除指标的零项后，以实际双射l_i=w_i u_i得到准确加权度数纤维；对原预算索引按真实加权成本逐层分组并以全一几何级数取累计系数。真实代数同态expand保持和积，通过分母常数项非零及逆元消去证明实际一维有理因子，得到原文正式生成式。仅L24–29，不声称后续解析可延拓、系数界或极点渐近。
