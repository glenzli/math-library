# 第十三章　两个低能态若接不上，平均以后还能免费吗

设材料只有两个零能量梯度，平均边界要求介于两者之间。若两态能无裂缝地拼成细条，上一章的构造使平均形变几乎不花能量；若连一条接缝都接不上，却不能只凭直觉断定所有复杂图案同样失败。本章在二维给出完整的两态判据：秩一相连时下确界为零；秩二不同的两态之间，行列式的边界约束逼出一个正的能量缺口。证明不猜具体微结构，直接量化任何方案离两个零能量状态还有多远。

## 13.1　两个井、同一份仿射边界

本章取 $Q=(0,1)^2$，用 Frobenius 范数 $|G|$。给定两矩阵 $A,B$，定义
$$
W_{A,B}(G)=\min\{|G-A|^2,\ |G-B|^2\}.
$$
把 $A,B$ 称作两个能量井。对固定边界梯度 $F$，考察
$$
\mathcal E_{A,B}(F)=\inf\left\{
\int_Q W_{A,B}(\nabla u)\,dx:\ u-Fx\in W_0^{1,2}(Q;\mathbb R^2)\right\}.
$$
逐点普通凸包在 $A$ 到 $B$ 的线段上为零：任意凸下界在两端不超过零，在线段内也不超过零，而零函数本身就是下界。这并不直接给 $\mathcal E_{A,B}$，因为积分里的矩阵必须来自同一个形变的梯度。

**命题 13.1。** 若 $\operatorname{rank}(B-A)\le1$，则对每个 $\theta\in[0,1]$，有 $\mathcal E_{A,B}((1-\theta)A+\theta B)=0$。

**证明。** 若 $A=B$ 或 $\theta$ 为端点，取仿射形变即可。其他情形用定理 12.2 构造 $F+\nabla\phi_k$，交换所用两井的标记使比例为所需。能量极限是两井能量的加权平均零。由于能量非负，下确界就是零。$\square$

## 13.2　行列式保留了普通平均漏掉的约束

对 $u-Fx\in W_0^{1,2}$，先回顾两条均值条件：
$$
\int_Q\nabla u\,dx=F,\qquad \int_Q\det\nabla u\,dx=\det F .
$$
第一条由分部积分和零边界值给出。第二条可从第十一章的同一恒等式延伸到指数 $2$：对光滑紧支撑的扰动 $\phi$，展开 $\det(F+\nabla\phi)$，一次项的积分为零，二次项 $\det\nabla\phi$ 是散度，积分也为零。对一般 $W_0^{1,2}$ 扰动，用光滑紧支撑函数强逼近，两个一阶导数的乘积经 Cauchy–Schwarz 在 $L^1$ 中收敛，故恒等式保持。这一步只需强逼近，不声称任意 $W^{1,2}$ 弱极限下行列式在 $L^1$ 弱连续。

**定理 13.2。** 若 $\operatorname{rank}(B-A)=2$，记 $s_{\min}>0$ 为 $B-A$ 的最小奇异值。对 $0<\theta<1$，
$$
\mathcal E_{A,B}((1-\theta)A+\theta B)
\ge \frac{s_{\min}^2}{2}
\left(\sqrt{1+4\theta(1-\theta)}-1\right)^2>0.
$$

**证明。** 先取 $A=0,B=I$ 和 $F=\theta I$。给定可行 $u$，令 $G=\nabla u$，逐点以 $\chi(x)\in\{0,1\}$ 选择离 $G$ 最近的井 $\chi I$（并列时选零），写 $R=G-\chi I$。于是能量 $E=\int_Q|R|^2$。由于 $\chi^2=\chi$，
$$
\det G-\tfrac12\operatorname{tr}G
=(\chi-\tfrac12)\operatorname{tr}R+\det R.
$$
左端积分是 $\theta^2-\theta$，因为行列式和梯度平均都已固定。右端用 $|\operatorname{tr}R|\le\sqrt2|R|$、$|\det R|\le |R|^2/2$（对两列用面积界与算术几何平均）以及 $|Q|=1$，得到
$$
\theta(1-\theta)\le \sqrt{E/2}+E/2.
$$
设 $v=\sqrt{E/2}$，解 $v^2+v\ge\theta(1-\theta)$ 即得所求特例。

一般情形设 $D=B-A$，令 $\widetilde u=D^{-1}(u-Ax)$。它有边界梯度 $\theta I$，且 $|\nabla u-A|\ge s_{\min}|\nabla\widetilde u|$，$|\nabla u-B|\ge s_{\min}|\nabla\widetilde u-I|$；取最小值平方、积分并用特例，证明完成。$\square$

标准模型中，单纯拿 $\theta$ 比例的 $I$ 和 $1-\theta$ 比例的零，确能给出正确的平均矩阵；但平均行列式会是 $\theta$，不可能等于仿射边界要求的 $\theta^2$。能量下界就是把这一差距对近似两井的情形做成定量不等式。结论限于所述两井、二维梯度模型，不把秩一性误用为多个井或任意非线性能量的完整判据。

## 13.3　习题

<div data-mb-exercise="ch13-ex01">

**1.** 对 $A=0,B=I$、$\theta=1/2$，写出定理 13.2 的数值下界（可保留根号），并用仿射形变给出上界。

</div>

<div data-mb-exercise="ch13-ex02">

**2.** 取 $A=0,B=e_1\otimes e_2$、$0<\theta<1$。证明能量下确界为零，但不存在达到零能量的允许形变。提示：检查第一分量沿 $x_1$ 的弱导数及其左边界值。

</div>

<div data-mb-exercise="ch13-ex03">

**3.** 令 $A=\begin{pmatrix}0&1\\0&0\end{pmatrix}$、$B=A+\operatorname{diag}(2,3)$。给出中点边界梯度时 $\mathcal E_{A,B}$ 的具体上下界。

</div>

<div data-mb-exercise="ch13-ex04">

**4.** 在标准两井模型中，若 $R=\nabla u-\chi I$ 如证明中选取，证明所选高井体积分数满足 $|\int_Q\chi-\theta|\le \sqrt{E/2}$。为什么仅这条比例信息不能排除任意小的能量？

</div>

<div data-mb-exercise="ch13-ex05">

**5.** 设 $A\ne B$，且平均梯度 $F$ 不在穿过 $A,B$ 的仿射直线上，设 $\Pi$ 是垂直于 $B-A$ 的矩阵子空间的正交投影。证明 $\mathcal E_{A,B}(F)\ge|\Pi(F-A)|^2$，并说明这与定理 13.2 的障碍有何区别。

</div>

[查看本章题解](SOLUTIONS.md#第十三章)
