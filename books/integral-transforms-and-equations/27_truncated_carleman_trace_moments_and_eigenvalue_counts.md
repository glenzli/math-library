# 第二十七章　把无界半轴切成有限尺度窗，离散特征值怎样重建连续谱

上一章的 Carleman 算子在整个正半轴上具有连续谱，没有平方可积本征向量。若把它限制在一个有限的正半轴区间，再将该区间在对数尺度上不断扩大，所得积分算子却是紧的，每个窗中都存在离散本征值。此处容量增加的自然参数不是原变量的区间长度，而是对数长度，因为实际的核在对数坐标上是平移不变的。本章先用正 Fourier 乘子建立每个截断的迹，然后按积分核循环求出所有固定幂的单位长度迹，在此基础上证明一个精确的特征值数量极限。结论不会依赖把连续谱错误地看成某一列固定离散本征值。

## 27.1 有限对数窗上的正紧算子

令 $k(t)=1/(2\cosh(t/2))$，乘子仍为 $m(\xi)=\pi/\cosh(\pi\xi)$。对 $L>0$ 定义区间 $I_L=(0,L)$，积分算子
$$
 (K_Lu)(t)=\int_0^L k(t-s)u(s)\,ds
 \qquad(t\in I_L).
$$
由上一章的酉换元，这是原 Carleman 算子在正半轴区间 $(1,e^L)$ 上的压缩；平移对数窗的起点只使原区间作乘法缩放，因此不会改变本征值。定义零延拓 $E_L:L^2(I_L)\to L^2(\mathbb R)$，则 $K_L=E_L^*(k*)E_L$。

**命题 27.1（正性、迹与最大读数）。** 对每个 $L>0$，$K_L$ 正、自伴、迹类且无核。其本征值可按非增顺序记为
$$
 \pi>\lambda_1(L)\ge\lambda_2(L)\ge\cdots>0,
 \qquad\lambda_j(L)\downarrow0 .
$$
而
$$
 \operatorname{tr}K_L=\frac L2,\qquad \|K_L\|<\pi,\qquad
 \lim_{L\to\infty}\|K_L\|=\pi.
$$

**证明。** 上一章的乘法表明整轴卷积非负、自伴、范数为 $\pi$，故压缩也非负、自伴且范数不超过 $\pi$。更具体地令 $B_L=M_{\sqrt m}\mathcal F E_L:L^2(I_L)\to L^2(\mathbb R)$。则
$$
 K_L=B_L^*B_L.
$$
该算子 $B_L$ 的积分核为 $(2\pi)^{-1/2}\sqrt{m(\xi)}e^{-i\xi s}$，因此 Hilbert–Schmidt 范数平方是
$$
 \|B_L\|_{\mathrm{HS}}^2
 =\frac L{2\pi}\int_{\mathbb R}m(\xi)d\xi=Lk(0)=\frac L2.
$$
倒数第二式使用 Fourier 反演（$k,m$ 均可积），故 $B_L^*B_L$ 是迹类，迹恰等于该平方范数。因 $m>0$ 几乎处处，非零的 $u$ 经 $\mathcal F E_L$ 后仍非零，且
$$
 \langle K_Lu,u\rangle
 =\int_{\mathbb R}m(\xi)|\mathcal F E_Lu(\xi)|^2\,d\xi>0 .
$$
所以算子无核。正迹类算子紧，由紧自伴谱定理得到所列正本征值序列。没有一个非零向量能使上述积分达到 $\pi\|u\|^2$，因为 $m<\pi$ 几乎处处；紧正非零算子的范数由本征值取到，故 $\|K_L\|<\pi$。

然而取 $u_L(t)=L^{-1/2}$ 的常函数，单位范数，得到
$$
 \langle K_Lu_L,u_L\rangle
 =\int_{-L}^L(1-|s|/L)k(s)\,ds\longrightarrow\int_\mathbb R k(s)\,ds=\pi .
$$
最后一步由主导收敛。结合统一的范数上界得到范数极限。证毕。

## 27.2 固定幂的单位长度迹

设 $r$ 为正整数，则 $\operatorname{tr}K_L^r=\sum_{j\ge1}\lambda_j(L)^r$。迹类和范数上界使该和有限，即使窗中的本征值有无穷多个。对于 $r\ge2$，它还可直接从积分核循环读取。

**命题 27.2（循环积分公式）。** 当整数 $r\ge2$，
$$
 \operatorname{tr}K_L^r
 =\int_{I_L^r}\prod_{j=1}^r k(t_j-t_{j+1})
       \,dt_1\cdots dt_r,\qquad t_{r+1}=t_1.
$$

**证明。** 有限区间上的核连续有界，$K_L^{r-1}$ 的积分核由 $r-1$ 份核作迭代积分得到，也是连续核。两者皆为 Hilbert–Schmidt 算子，取正交基并用 Parseval 恒等式可得到乘积取迹公式
$$
 \operatorname{tr}(VW)=\int_{I_L^2}V(t,s)W(s,t)\,dt\,ds
$$
对平方可积核的 Hilbert–Schmidt 算子成立：右边正是 $V^*$ 与 $W$ 的 Hilbert–Schmidt 内积（根据内积的线性约定可能交换次序后取共轭，迹的循环性给同一表达）。在此取 $V=K_L,W=K_L^{r-1}$，展开后者的核，再用 Fubini 得循环积分。证毕。

**定理 27.3（每单位对数长度的迹矩极限）。** 对每个固定正整数 $r$，
$$
 \lim_{L\to\infty}\frac1L\operatorname{tr}K_L^r
 =\frac1{2\pi}\int_{\mathbb R}m(\xi)^r\,d\xi .
$$

**证明。** $r=1$ 的结论已由命题 27.1 给出。设 $r\ge2$，在命题 27.2 的积分中令 $u_1=0$、$u_j=t_j-t_1$（$2\le j\le r$）、$u_{r+1}=0$。换元 Jacobian 为一。固定这些 $u_j$ 时，要使全部 $t_j=t_1+u_j$ 位于 $(0,L)$，允许的 $t_1$ 长度恰为
$$
 \left(L-\bigl(\max_j u_j-\min_j u_j\bigr)\right)_+ .
$$
故
$$
 \frac1L\operatorname{tr}K_L^r
 =\int_{\mathbb R^{r-1}}
 \left(1-\frac{\max_j u_j-\min_j u_j}{L}\right)_+
 \prod_{j=1}^r k(u_j-u_{j+1})\,du_2\cdots du_r .
$$
括号内的因子非负、不超过一，并对每个固定的 $u_2,\ldots,u_r$ 趋于一。乘积为非负，且其积分恰是 $k$ 的 $r$ 次卷积在零点的值 $(k^{*r})(0)$；这由反复使用卷积定义或 Tonelli 得出。由于 $k\in L^1\cap L^\infty$，
$$
 0\le (k^{*r})(0)\le\|k\|_\infty\|k\|_1^{r-1}<\infty .
$$
因此主导收敛得到极限 $(k^{*r})(0)$。Fourier 变换把卷积转成 $m^r$，它仍可积；以未归一化的乘子约定作 Fourier 反演，就得到 $(k^{*r})(0)=(2\pi)^{-1}\int m^r$。证毕。

这个论证显示，固定幂的积分在扩大窗时，每组相对坐标可以在约 $L$ 个位置放置，边缘损失在除以 $L$ 后消失。因此归一化的谱矩是平移不变乘子的矩，而不是取有限算子的特定一个本征值作为极限。

对于平方迹还可以计算有限窗口的精确式。由命题 27.2 和一维差变量换元，
$$
 \operatorname{tr}K_L^2
 =\int_{-L}^L(L-|u|)k(u)^2\,du .
$$
对 $L$ 求导，边界处的因子为零，剩余积分为
$$
 \frac d{dL}\operatorname{tr}K_L^2
 =\int_{-L}^L k(u)^2du=\tanh(L/2).
$$
从 $L=0$ 的迹为零积分就得到
$$
 \operatorname{tr}K_L^2=2\log\cosh(L/2).
$$
除以 $L$ 趋向一，与迹矩公式中 $(2\pi)^{-1}\int m^2=1$ 符合。

## 27.3 从多项式谱矩到连续测试函数

每个固定窗中的本征值数是无穷的，给每个本征值单位权重的计数测度在零点附近有无穷总质量。所以不能无条件地用任意连续测试函数将迹矩扩展，必须控制测试函数在零点附近的行为。

**定理 27.4（谱分布的连续测试）。** 设 $\varphi:[0,\pi]\to\mathbb R$ 连续且可以写成
$$
 \varphi(\lambda)=\lambda h(\lambda),\qquad h\in C([0,\pi]).
$$
则
$$
 \lim_{L\to\infty}\frac1L\sum_{j=1}^\infty\varphi(\lambda_j(L))
 =\frac1{2\pi}\int_{\mathbb R}\varphi(m(\xi))\,d\xi .
$$
两边皆绝对收敛。

**证明。** 由 $h$ 有界且 $\sum_j\lambda_j(L)=L/2$，左边的和绝对收敛。右边由 $m\in L^1$ 同样成立。对任意 $\eta>0$，Weierstrass 逼近定理给多项式 $p$ 使 $\sup_{[0,\pi]}|h-p|\le\eta$；则多项式 $\lambda p(\lambda)$ 不含常数项，适用定理 27.3 的有限线性组合。因此谱测试 $\lambda p(\lambda)$ 的两个表达式有相同极限。将原测试替换为它的误差左边至多
$$
 \frac{\eta}{L}\sum_j\lambda_j(L)=\eta/2,
$$
右边也至多 $(2\pi)^{-1}\eta\int m=\eta/2$。令 $\eta\downarrow0$ 就得到所称等式。证毕。

特别地，任何在零的一个邻域内恒为零的连续函数都符合这一假设。这将允许我们计算大于指定正阈值的本征值数量。

## 27.4 大于固定阈值的本征值计数

固定阈值 $\alpha\in(0,\pi)$，定义
$$
 N_L(\alpha)=\#\{j:\lambda_j(L)>\alpha\},
$$
按本征值重数计。由于迹有限，这个计数有限，且粗略有 $N_L(\alpha)\le L/(2\alpha)$。准确的渐近系数可以从上一章的乘子直接求出。

**定理 27.5（特征值数量极限）。** 对任意固定 $0<\alpha<\pi$，
$$
 \lim_{L\to\infty}\frac{N_L(\alpha)}{L}
 =\frac1{\pi^2}\operatorname{arcosh}\left(\frac{\pi}{\alpha}\right).
$$

**证明。** 取充分小的 $\eta>0$ 使 $\alpha-\eta>0$、$\alpha+\eta<\pi$。令 $\varphi_\eta^-$ 在 $[0,\alpha]$ 上为零，在 $[\alpha,\alpha+\eta]$ 上从零连续线性上升到一，之后为一。令 $\varphi_\eta^+$ 在 $[0,\alpha-\eta]$ 上为零，在 $[\alpha-\eta,\alpha]$ 上线性升到一，之后为一。则
$$
 \varphi_\eta^-\le\mathbf1_{(\alpha,\pi]}\le\varphi_\eta^+ .
$$
两函数在零的邻域都为零，所以定理 27.4 给出各自单位长度的谱和极限。令 $\eta\downarrow0$，由于 $\{\xi:m(\xi)=\alpha\}$ 只有两个点，左右测试函数在几乎处处都趋于所需的指示函数。而且当 $\eta\le \alpha/2$ 时，它们的复合都支持在 $\{m\ge\alpha/2\}$ 上，该集合测度有限。由主导收敛及夹逼，
$$
 \lim_{L\to\infty}\frac{N_L(\alpha)}L
 =\frac1{2\pi}|\{\xi:m(\xi)>\alpha\}| .
$$
现在代入 $m(\xi)=\pi/\cosh(\pi\xi)$。不等式等价于 $\cosh(\pi\xi)<\pi/\alpha$，给区间
$$
 |\xi|<\frac1\pi\operatorname{arcosh}(\pi/\alpha).
$$
它的长度为 $2\operatorname{arcosh}(\pi/\alpha)/\pi$，再除以 $2\pi$ 即得所述公式。证毕。

这个极限的阈值固定为严格正数；若阈值随 $L$ 同时趋于零，就需要另行控制极限误差。也不能把 $\alpha=0$ 代进去，因为每一个有限窗的非零本征值数量本身已是无穷。原无界半轴中谱的连续性，在此通过单位对数长度的计数分布而不是一列固定编号本征值表现出来。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1** 独立计算 $\int_{\mathbb R}m(\xi)\,d\xi$ 和 $\int_{\mathbb R}m(\xi)^2\,d\xi$，由迹矩定理核对第一、第二个单位长度极限。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2** 从 $\operatorname{tr}K_L^2=\int_{-L}^L(L-|u|)k(u)^2du$ 出发，求一个对数窗长度 $L=\log4$ 时的平方迹，并与同窗的一次迹比较。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3** 计算第三幂的单位长度迹极限。提示：先令 $y=\pi\xi$，再以 $t=\tanh y$ 换元。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4** 设阈值 $\alpha=\pi/2$。求 $N_L(\alpha)/L$ 的极限，并用一次迹给出粗上界。证明当 $L$ 足够大时，$\lambda_1(L)>\pi/2$。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5** 对 $\varphi(\lambda)=\lambda(\pi-\lambda)$，求单位长度谱和的极限，并证明其为严格正数。解释这为何并不与 $\lambda_1(L)\to\pi$ 矛盾。

</div>

[本章习题解答](SOLUTIONS.md#第二十七章)
