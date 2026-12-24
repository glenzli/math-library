# 第三十一章　补上平方增量以后，为什么还可能缺一块面积

欧拉法漏掉的第一层随机变化，有时只是本段布朗增量的一个中心平方。它不需要看段内轨迹就能补上，标量 Milstein 法正是这样把强收敛阶从半阶提高到一阶。但如果两种不同的外界噪声交替作用，先走一小段第一种噪声、再走第二种，与反过来的结果不同。两组增量的端点并没有保留这个顺序。本章分别证明一阶修正和这个信息限制，澄清“公式少算了一项”究竟是在哪种意义上成立。

## 31.1 出现一个布朗方向时，二重积分可以改写成中心平方

考虑标量方程 $dX=b(X)dt+\sigma(X)dW$。假设 $b,\sigma$ 二次连续可微、本身和一二阶导均有界，初值确定，固定均匀网格 $t_k=kh$，$Nh=T$。令 $d(x)=\sigma(x)\sigma'(x)$。Milstein 单步用
$$
\Phi_k(x)=x+b(x)h+\sigma(x)\Delta W_k+
            \tfrac12 d(x)[(\Delta W_k)^2-h]
$$
推进。最后一项来自 $\int_{t_k}^{t_{k+1}}(W_s-W_{t_k})dW_s=((\Delta W_k)^2-h)/2$，可直接对平方用 Itô 公式验证。

**引理 31.1（局部余项的均值小于其均方根）。** 真解单步可写成 $X_{t_{k+1}}=\Phi_k(X_{t_k})+\delta_k$，且
$$
|\mathbb E(\delta_k\mid\mathcal F_{t_k})|\le Ch^2,\qquad
\mathbb E(|\delta_k|^2\mid\mathcal F_{t_k})\le Ch^3 .
$$

**证明。** 写 $t=t_k,x=X_t$。对 $s\in[t,t+h]$，有界系数和 Itô 等距给 $\mathbb E(|X_s-x|^2\mid\mathcal F_t)\le C(s-t)$。漂移余项 $\int_t^{t+h}[b(X_s)-b(x)]ds$ 的条件二阶矩至多 $Ch^3$，用时间 Cauchy–Schwarz 和 Lipschitz 性即可。其条件均值是 $O(h^2)$，因为对 $b(X_s)$ 用 Itô 公式，条件平均差只剩 $\int_t^s \mathcal L b(X_u)du$ 的条件期望，这里 $\mathcal L f=bf'+\sigma^2f''/2$、$\mathcal L b$ 有界。

对 $\sigma(X_s)$ 用 Itô 公式，得到 $\sigma(x)+\int_t^s \mathcal L\sigma(X_u)du+\int_t^s d(X_u)dW_u$。把它放进真解的扩散积分，抽出 $d(x)$ 的部分就得到 Milstein 中心平方项。剩下的外层随机积分条件均值为零。内层漂移积分的条件二阶矩至多为 $C(s-t)^2$；内层随机积分中，将 $d(X_u)$ 换成 $d(X_u)-d(x)$ 后，因 $d$ Lipschitz 及 Itô 等距，条件二阶矩也至多 $C(s-t)^2$。再在外层用一次等距，便得条件二阶矩 $Ch^3$。合并两个余项。 $\square$

## 31.2 局部误差不能都按绝对值相加

**定理 31.2（标量 Milstein 的网格强一阶）。** 令 $Y_{k+1}=\Phi_k(Y_k)$ 且 $Y_0=X_0$。则 $\max_{k\le N}\mathbb E|X_{t_k}-Y_k|^2\le C_T h^2$。这里是对各网格点均方取最大，不声称这个证明得到最大路径误差的均方。

**证明。** 写 $e=X_{t_k}-Y_k$，$\Delta=\Phi_k(X_{t_k})-\Phi_k(Y_k)$。给定该步起点的信息，$\Delta$ 的均值 $m$ 满足 $|m|\le(1+Ch)|e|$。随机部分由 $\Delta W_k$ 及它的中心平方组成，二者条件不相关，条件方差分别为 $h,2h^2$。由系数的 Lipschitz 性，$\|\Delta-m\|_{2\mid\mathcal F_{t_k}}\le C h^{1/2}|e|$，且 $\mathbb E(\Delta^2\mid\mathcal F_{t_k})\le(1+Ch)e^2$。下一步误差为 $\Delta+\delta_k$。交叉项的条件绝对值，分为 $m$ 乘余项的条件均值，及中心部分与余项的 Cauchy–Schwarz 上界，两块均至多 $C h^2|e|$。用 Young 不等式将其吸收入 $Ch e^2+Ch^3$。引理也给余项平方 $Ch^3$，故新均方不超过 $(1+Ch)\mathbb E e^2+Ch^3$，从零初值迭代得所示结论。 $\square$

真正获得一阶用到了局部余项的较小条件均值，而不是逐步把局部均方根上界直接相加。这个修正的原始出处见 [Milstein 的论文](https://doi.org/10.1137/1119062)。

## 31.3 两个方向：知道两条增量，还不知道先后顺序

考虑独立布朗运动 $W^1,W^2$，过程从零出发，$dX=dW^1,\ dY=X\,dW^2$。在网格区间内，将 $Y$ 的增量分成 $W^1_{t_k}\Delta W^2_k+I_k$，其中
$$
I_k=\int_{t_k}^{t_{k+1}}(W^1_s-W^1_{t_k})\,dW^2_s.
$$

**命题 31.3（仅靠网格的均方下界）。** 令 $\mathcal G_h$ 由两个布朗运动的所有网格增量生成，则
$$
\mathbb E(Y_T\mid\mathcal G_h)
=\sum_{k=0}^{N-1}\left(W^1_{t_k}\Delta W^2_k+
                      \tfrac12\Delta W^1_k\,\Delta W^2_k\right),\qquad
\inf_{Z\in L^2(\mathcal G_h)}\mathbb E|Y_T-Z|^2=Th/4.
$$

**证明。** 在一个长度 $h$ 的区间中，条件于两个端点增量，两个布朗桥仍独立。对 Itô 左端和的每项，第一分量在局部时刻 $s$ 的条件均值为 $(s/h)\Delta W^1$，第二分量下一段的条件增量均值为 $(\Delta s/h)\Delta W^2$，由高斯线性条件均值而得。将这些积求和并取极限，利用左端和在 $L^2$ 收敛且条件期望是收缩，得到 $\mathbb E(I_k\mid\mathcal G_h)=\Delta W^1_k\Delta W^2_k/2$。其它区间的端点增量不影响本段的条件均值。由 Itô 等距 $\mathbb E I_k^2=h^2/2$；条件均值的平方期望为 $h^2/4$，故投影残差方差 $h^2/4$。各区间的投影残差是对应区间布朗增量过程的函数，独立且中心化，故总残差方差 $Th/4$。最后，条件期望是在网格信息生成空间上的 $L^2$ 正交投影，达到且下界住其它一切可测估计。 $\square$

这一失去的量可写成两个交叉 Itô 积分之差的一半，也就是有向面积的随机部分。与上一章欧拉漏掉的中心平方不同，它并不是网格增量的函数。这个只看端点的限制是 [Clark 与 Cameron 的原始收敛率例子](https://doi.org/10.1007/BFb0004007)所揭示的问题；它不禁止额外模拟区间内部信息，也不是说所有多维模型都恰巧遇到同样的障碍。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 对标准布朗增量，求 $(\Delta W)^2-h$ 的均值、方差，并证明它与 $\Delta W$ 不相关。独立性是否也由这些性质推出？

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 对 $dX=\mu Xdt+\sigma XdW$，写出形式上的 Milstein 单步乘数。与真解的指数单步作二阶布朗展开，说明中心平方项怎样出现；不要直接援引 31.2 给无界系数结论。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 在定理 31.2 的条件下，若 $\sigma$ 为常数，Milstein 就是欧拉法。这能给这类方程的欧拉法什么结论？和上一章的半阶界矛盾吗？

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 对双布朗的一个区间，把另一种积分记为 $I_{21}=\int (W^2_s-W^2_{t_k})dW^1_s$。用乘积公式说明两种积分之和由端点确定，并求它们之差的一半给定端点的均值，以及其无条件二阶矩。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 保留宏步长 $h$，但每段都额外看见 $q$ 个等长小段的两个布朗增量。求命题 31.3 的最小终点均方误差。如果 $q$ 与 $h$ 无关，这种做法能得到宏步长的一阶均方根收敛吗？

</div>
