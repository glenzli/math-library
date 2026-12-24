# 第二十九章　让多个近端映射的平均真正对应一个凸函数

上一章证明加权预解平均产生新的极大单调关系，但一般的极大单调关系未必是凸函数的次梯度。若每个输入原本就来自一个闭凸函数，是否可以把平均后的近端映射写成另一个具体凸函数的近端映射？直接对原函数作点值平均可能因定义域不相交而恒为无穷，即使定义域相同，其近端步骤也一般不等于各个近端步骤的平均。本章构造近端平均，证明它具有明确的重心变分解释，并且精确平均 Moreau 包络与近端映射，同时与 Fenchel 共轭在互逆尺度下交换。

## 29.1 在重心约束下进行凸组合

设 $H$ 为实 Hilbert 空间，$f_i:H\to(-\infty,+\infty]$ 是真、下半连续凸函数，$i=1,\ldots,m$；$\lambda_i>0$、$\sum_i\lambda_i=1$。固定 $\gamma>0$。令 $q_\gamma(x)=\|x\|^2/(2\gamma)$。

定义近端平均为
$$
 p_\gamma(x)=
 \inf_{\sum_i\lambda_i x_i=x}
 \left\{\sum_i\lambda_i f_i(x_i)
       +\frac1{2\gamma}\sum_i\lambda_i\|x_i-x\|^2\right\}.
 \tag{29.1}
$$
它允许每个函数在不同位置 $x_i$ 贡献函数值，只要求这些位置的加权重心是目标位置 $x$。二次项惩罚各位置相对重心的偏离。因而即使 $\cap_i\operatorname{dom} f_i$ 为空，只要各定义域非空，仍能选出一个重心处的有限候选值。

**定理 29.1（近端平均的闭凸性及共轭表达）。** $p_\gamma$ 是真下半连续凸函数。当其值有限时，(29.1) 的下确界由唯一一组 $(x_i)$ 达到。并且
$$
 p_\gamma=\left[\sum_i\lambda_i(f_i+q_\gamma)^*\right]^*
 -q_\gamma. \tag{29.2}
$$

**证明。** 在重心约束下，利用 Hilbert 空间的平方范数分解，
$$
 \sum_i\lambda_i\|x_i-x\|^2=\sum_i\lambda_i\|x_i\|^2-\|x\|^2.
$$
于是令 $h=p_\gamma+q_\gamma$，可写为
$$
 h(x)=\inf_{\sum_i\lambda_i x_i=x}\sum_i\lambda_i(f_i+q_\gamma)(x_i).
$$
每个真闭凸函数 $f_i$ 有连续仿射下界（由上图分离定理），故 $f_i+q_\gamma$ 二次强制，在有界上水平集内 $x_i$ 有界。特别地，乘以严格正的权重后总目标仍在整个乘积 Hilbert 空间上强制且有有限下界。在约束上若存在有限候选，则最小化序列有界，取弱收敛子列；线性重心约束弱闭，而各闭凸函数及平方范数弱下半连续，故最小值达到。目标严格凸，故最小点唯一。存在某些 $x_i$ 各自使 $f_i(x_i)<\infty$，在其重心处得到有限值，所以 $h$ 与 $p_\gamma$ 均真。

下半连续性方面，若 $x_n\to x$ 且 $\liminf h(x_n)$ 有限，取子列使其趋于下极限，并选相应最小点。由总目标强制性知各组坐标有界；取弱收敛子列，重心仍为 $x$，弱下半连续性给 $h(x)\le\liminf h(x_n)$。减去连续有限的 $q_\gamma$ 后得 $p_\gamma$ 下半连续。凸性可以直接从 (29.1) 看出：在重心约束上，平方差项作为 $(x,(x_i))$ 的联合变量是凸函数，重心约束为仿射，取下确界仍保持凸性。更具体地，在两个有限点的最小组之间作相同凸组合，即得凸性不等式。

最后对 $h$ 取共轭，消去重心约束：
$$
 \begin{aligned}
 h^*(y)&=\sup_x[\langle y,x\rangle-h(x)]\\
 &=\sup_{(x_i)}\sum_i\lambda_i[\langle y,x_i\rangle-(f_i+q_\gamma)(x_i)]\\
 &=\sum_i\lambda_i(f_i+q_\gamma)^*(y).
 \end{aligned}
$$
这里每个 $f_i+q_\gamma$ 具有仿射下界加正二次项，因此共轭在每个 $y$ 处有限，有限和的独立上确界可以分开。$h$ 是真闭凸函数，由双共轭定理 $h=h^{**}$，减去 $q_\gamma$ 即得 (29.2)。证毕。

## 29.2 包络和近端映射的精确平均

回顾 Moreau 包络及近端映射
$$
 e_\gamma f(x)=\inf_z[f(z)+q_\gamma(z-x)],\quad
 \operatorname{prox}_{\gamma f}(x)=\arg\min_z[f(z)+q_\gamma(z-x)].
$$
这里 $e_\gamma$ 的下标表示正则化尺度，不是熵数。真闭凸函数在 Hilbert 空间上的这个最小点唯一且对每个 $x$ 存在。

**定理 29.2（包络与近端映射同时平均）。**
$$
 e_\gamma p_\gamma(x)=\sum_i\lambda_i e_\gamma f_i(x), \tag{29.3}
$$
$$
 \operatorname{prox}_{\gamma p_\gamma}(x)
 =\sum_i\lambda_i\operatorname{prox}_{\gamma f_i}(x). \tag{29.4}
$$

**证明。** 将 (29.1) 代入 $e_\gamma p_\gamma(x)$ 的下确界变量 $z$。对于 $\sum_i\lambda_i z_i=z$，有
$$
 \sum_i\lambda_i\|z_i-z\|^2+\|z-x\|^2
 =\sum_i\lambda_i\|z_i-x\|^2.
$$
因此全部受约束的联合极小化等于不带共用重心变量的独立极小化：
$$
 e_\gamma p_\gamma(x)
 =\inf_{(z_i)}\sum_i\lambda_i[f_i(z_i)+q_\gamma(z_i-x)]
 =\sum_i\lambda_i e_\gamma f_i(x).
$$
右边唯一的联合最小点由各 $z_i=\operatorname{prox}_{\gamma f_i}(x)$ 组成。将它们的重心 $z=\sum_i\lambda_i z_i$ 带回原联合问题即得到一个最小点，所以 $z$ 必为唯一的 $\operatorname{prox}_{\gamma p_\gamma}(x)$。证毕。

由于 $\operatorname{prox}_{\gamma f}=J_{\gamma\partial f}$，上一章的逆图构造还给
$$
 \partial p_\gamma=R_\gamma(\partial f_1,\ldots,\partial f_m).
$$
所以当所有输入关系原本是次梯度时，预解平均不仅是极大单调的，而且仍是某个具体闭凸函数的次梯度。这个结论不需要逐一在多值图上进行循环单调性验证。

## 29.3 Fenchel 共轭与互逆步尺度

**定理 29.3（近端平均的共轭对偶）。** 以相同的权重，
$$
 [p_\gamma(f_1,\ldots,f_m)]^*
 =p_{1/\gamma}(f_1^*,\ldots,f_m^*). \tag{29.5}
$$

**证明。** 第九章的 Moreau 对偶包络恒等式为
$$
 e_\gamma f(x)+e_{1/\gamma} f^*(x/\gamma)=q_\gamma(x).
$$
因此由 (29.3) 和 $\sum_i\lambda_i=1$，
$$
 \begin{aligned}
 e_{1/\gamma}p_\gamma^*(x/\gamma)
 &=q_\gamma(x)-e_\gamma p_\gamma(x)\\
 &=\sum_i\lambda_i e_{1/\gamma} f_i^*(x/\gamma).
 \end{aligned}
$$
再对共轭函数族在步尺度 $1/\gamma$ 应用 (29.3)，得右端是 $e_{1/\gamma}p_{1/\gamma}(f_i^*)(x/\gamma)$。还需要证明相同的包络决定原函数。对任意真闭凸函数 $g$，从包络下确界直接取共轭：
$$
 \begin{aligned}
 (e_\eta g)^*(u)
 &=\sup_{x,z}\{\langle u,x\rangle-g(z)-q_\eta(x-z)\}\\
 &=\sup_z[\langle u,z\rangle-g(z)]
 +\sup_w[\langle u,w\rangle-q_\eta(w)]\\
 &=g^*(u)+\frac\eta2\|u\|^2.
 \end{aligned}
$$
因此同一正尺度的包络相等，便有原函数共轭相等；闭凸函数的双共轭恢复原函数，得 (29.5)。证毕。

这个证明同时精确确定了函数的加法常数。仅仅证明近端映射相同，即使能推出两个次梯度图相同，也不足以在不处理常数的情况下直接宣布两个函数完全相同。

## 29.4 二次函数与不相交指示函数

**例 29.4（二次函数的调和尺度）。** 在实直线上取 $f_i(x)=a_i x^2/2$，$a_i\ge0$。每个近端映射为 $x/(1+\gamma a_i)$。由 (29.4)，平均的近端映射是该乘数的加权平均。预解公式或 (29.2) 的二次共轭计算给
$$
 p_\gamma(x)=\frac{a_{\mathrm{eff}}}{2}x^2,\qquad
 a_{\mathrm{eff}}=\frac1\gamma\left[\left(\sum_i\frac{\lambda_i}{1+\gamma a_i}\right)^{-1}-1\right].
$$
例如直接由 $f_i+q_\gamma=(a_i+1/\gamma)x^2/2$，其共轭为 $y^2/[2(a_i+1/\gamma)]$，加权并再次取共轭，减去 $q_\gamma$ 即得上述式子。由此可核对无额外常数项。

**例 29.5（两个不同单点的指示函数）。** 若 $f_i=\delta_{\{c_i\}}$，定义为在 $c_i$ 处零、其他位置为 $+\infty$，则 (29.1) 中唯一有有限值的组是 $x_i=c_i$，其重心为 $\bar c=\sum_i\lambda_i c_i$。因此
$$
 p_\gamma(x)=\delta_{\{\bar c\}}(x)+\frac1{2\gamma}\sum_i\lambda_i\|c_i-\bar c\|^2.
$$
直接点值平均在不同单点之间处处为无穷，近端平均却是一个真函数，并将无法相容的约束转换成重心位置以及一个记录偏离的有限常数。其近端映射只读出位置 $\bar c$；而常数仍会出现在 Moreau 包络和 Fenchel 共轭中。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1** 在直线上取 $f_1(x)=x^2/2$、$f_2(x)=3x^2/2$，等权且 $\gamma=1$。计算近端平均及其近端映射，并与直接函数平均的近端映射比较。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2** 取两个单点指示函数 $\delta_{\{0\}},\delta_{\{2\}}$，等权、$\gamma=1$。求近端平均、Moreau 包络和近端映射。验证包络确实等于两个原包络的平均。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3** 对上一题直接求近端平均的 Fenchel 共轭，并验证共轭函数的近端平均恰给相同的函数（包括常数）。

</div>

<div data-mb-exercise="ch29-ex04">

**29.4** 若两个函数 $f_1,f_2$ 全部相同，证明其近端平均等于原函数。若各输入分别加常数 $c_i$，近端平均及近端映射如何改变？

</div>

<div data-mb-exercise="ch29-ex05">

**29.5** 设 $f_i$ 为同一个真闭凸函数 $f$ 的平移版本 $f_i(x)=f(x-a_i)$。利用定理 29.2 写出平均近端映射关于原 $\operatorname{prox}_{\gamma f}$ 的表达式。若 $f=\delta_{\{0\}}$，它简化为什么？

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
