# 第十八章　地形的形阻由哪一部分相位决定，小阻尼极限为何不同

固定地形和均流之间的交换不只看地形有多高，也看过山波是与它同相，还是相差四分之一周。前一章的正弦分量正好给出一个可核对的能量账。把阻尼逐步减小，还会遇到两种不同的极限：有限的几个离散波矢是否正中共振，以及一整段连续频率里的共振峰如何累计。如果先等到定常再减小阻尼，与在固定时刻减小阻尼，答案也不相同。

## 18.1 能量输入只从正交分量读出

令 $\langle\cdot\rangle$ 为周期面积归一化平均，对实的光滑零均值扰动定义
$$
\mathcal E=-\tfrac12\langle \psi q\rangle
=\tfrac12\langle |\nabla\psi|^2+\lambda\psi^2\rangle,
\qquad F_{\rm top}=\langle h\psi_x\rangle .
$$
这里 $F_{\rm top}$ 的正负按这个式子约定；用它表达本模型中地形对背景东向流的形阻账。

**命题 18.1（扰动能量平衡）。** 由（17.1）得到
$$
\mathcal E'=-U F_{\rm top}-2r\mathcal E .
\tag{18.1}
$$
在 $r>0$ 的定常解中，$-U F_{\rm top}^*=2r\mathcal E_*\ge0$。这表示定常扰动的能量由保持不变的背景流提供，随后由阻尼耗去。

**证明。** 周期分部积分使位涡反演算子自伴，故 $\mathcal E'=-\langle\psi q_t\rangle$。代入（17.1），其中 $\langle\psi q_x\rangle=0$ 来自位涡算子与 $\partial_x$ 交换以及周期分部积分；$\langle\psi\psi_x\rangle$ 也为零。剩下 $U\langle\psi h_x\rangle+r\langle\psi q\rangle=-U F_{\rm top}-2r\mathcal E$。这一计算不演化均流 $U$，也不描述共振后产生的非线性饱和。

若地形只有一支余弦，$\psi^*$ 的同相项对 $F_{\rm top}$ 无贡献，因为 $\cos\theta\sin\theta$ 的平均为零。式（17.5）中的正交项求导后成为余弦，才与地形出现非零的平均积。

## 18.2 离散频率：略偏一点和正好打中不一样

设地形只有有限多个 Fourier 模态，并保留前章记号。Parseval 和（17.3）给定常能量耗散率
$$
D_*:=2r\mathcal E_*=-U F_{\rm top}^*
=rU^2\sum_{m\ne0}\frac{k^2|h_m|^2}{\mu_m(r^2+\omega_m^2)} .
\tag{18.2}
$$
实地形的正负波矢都在这个和里；若改用单个余弦实振幅，须把它对应的两个系数一起算。对有非零驱动的有限波数集，令
$$
C_{\rm res}=U^2\sum_{\substack{m\ne0\\\omega_m=0}}\frac{k^2|h_m|^2}{\mu_m}.
$$
那么 $D_*=C_{\rm res}/r+O(r)$，因为其余有限项中的非零频率固定离开零。若没有地形激发共振波，耗散趋零；若 $C_{\rm res}>0$，形式上的定常耗散随 $1/r$ 增长。这是在先等到稳态、保持背景和地形不动的线性模型结论，不能不加条件外推到任意小的实际阻尼。

从零初值出发，对精确共振的一个模式，实际系数为
$$
\psi_m(t)=\frac{ikU h_m}{\mu_m}\frac{1-e^{-rt}}{r}.
$$
先固定 $t$ 再令 $r\downarrow0$，右侧有有限极限 $ikU h_m t/\mu_m$。这和先等到稳态再令 $r$ 很小，是两种不同的问法：达到稳态要等一个与 $1/r$ 同阶的时间。

## 18.3 连续频率：一根高峰的面积仍然有限

考虑把不同失谐频率 $\omega$ 的贡献按一个有界、在零点连续的权密度 $g(\omega)$ 积分。固定其余慢变因子之后，式（18.2）的频率因子为
$$
\int_{\mathbb R}\frac{r}{r^2+\omega^2}g(\omega)\,d\omega
\ \longrightarrow\ \pi g(0),\qquad r\downarrow0 .
\tag{18.3}
$$
证明是令 $\omega=rz$，积分变成 $\int_{\mathbb R}g(rz)/(1+z^2)\,dz$。分母的倒数可积，分子有界且逐点趋于 $g(0)$，由控制收敛定理，乘子是 $\int(1+z^2)^{-1}dz=\pi$。峰高是 $1/r$，有效宽度却与 $r$ 同阶。这里从一开始就假设了连续且在零附近正则的频率权重；不能把它直接代入离散波矢的和，也不声称任意连续波矢分布经频率变换后都给出这样的密度。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 对前章 $h=A\cos(kx+\ell y)$ 的稳态，从（17.5）直接求 $F_{\rm top}^*$ 和 $\mathcal E_*$，核对（18.1）的常数及正负号。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 令 $\lambda=0,\beta=U=1$，$h=\cos x+\cos(2x)$。分别求这两个实模态对 $D_*$ 的贡献，区分小阻尼极限的量级。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 若地形只激发一个实共振模态，初态为零，求 $\mathcal E(t)/\mathcal E_*$，再求振幅达到定常振幅一半的时间。解释固定 $t$ 时阻尼耗散为何不会沿 $1/r$ 发散。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 在（18.3）取 $g=\mathbf1_{[-W,W]}$，其中 $W>0$，直接积分。若只保留 $|\omega|\ge\delta>0$ 的部分，剩余积分在小阻尼时至多多大？

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 取 $g(\omega)=\omega^2\mathbf1_{[-1,1]}$，计算（18.3）的积分与首项量级。虽然核在零处达到 $1/r$，为何极限仍为零？

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
