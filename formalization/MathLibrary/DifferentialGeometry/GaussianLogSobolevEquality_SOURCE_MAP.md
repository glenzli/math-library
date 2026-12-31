# Exercise 49.4 — actual Gaussian log-Sobolev equality

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter49 lines176–180, answer2479–2483, context75–88/133–154.

完整原练习49.4及配答：任意实a、任意正K，真实Mathlib gaussianReal 0 (Real.toNNReal K⁻¹) 概率测度，直接复用既有标准真实均值、方差、MGF闭式、所有指数可积及MGF解析导数定理；证明方差确为1/K，而不是假设一个矩母函数值。真测试u(x)=exp(ax/2)，真实u²=exp(ax)、实际平方积分A=exp(a²/(2K))及其正性；由所有指数实际可积域、实际MGF求导，计算真正一阶倾斜矩∫x exp(ax)=(a/K)A且可积。实际原(49.7)的归一对数熵积分∫u²log(u²/A)逐点分解成真实可积的一阶倾斜项与指数项，实际Bochner积分代数得原配答Ent=Aa²/(2K)；真实hasDerivAt与Mathlib real gradient等价读数得到u'=(a/2)u，真正平方范数积分可积且等于a²A/4，乘2/K准确等熵。显式验证三项及配答的全部可积性；不限a符号、不排除a=0。纯复用标准Gaussian分析库，无一般LSI、非紧谱、OU半群或一般流形估计已完成之主张。

Exact source SHA256: 62327b763a2ae08f5da51e1e4095af521ed8ec4b53e90321522978bd211f4075

Exact answer SHA256: 95e6fa4206d5c5ba137819198d537aed19d3ee5d4c0ccbf345db0c1e6d4d7a17
