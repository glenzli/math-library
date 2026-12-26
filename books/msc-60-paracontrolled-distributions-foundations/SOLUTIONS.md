# 习题解答

## 第一章　低频怎样调制高频，共振怎样落回常数

<div data-mb-solution="para-sol-01-01" data-mb-for="para-01-01">

**1.1　逐带截断的连续函数。** 因为 $\|e_k\|_\infty=1$，去掉前 $J+1$ 带后，剩余级数的上确界范数至多

$$
\sum_{j>J} b_j(f)\le \|f\|_\alpha\sum_{j=J+1}^\infty 2^{-\alpha j}
=\frac{2^{-\alpha(J+1)}}{1-2^{-\alpha}}\|f\|_\alpha .
$$

绝对和有限，也证明了这条尾部级数一致收敛。在 $\mathcal A^0$ 中，取 Fourier 数据对应的形式级数 $\sum_{j\ge1}\cos(2^j x)$。$\pm2^j$ 恰在 $B_j$，每带系数的绝对和为 $1$，故这组数据的 $\mathcal A^0$ 范数为 $1$。然而保留前 $J$ 个非零带的部分和在 $x=0$ 处为 $J$，因而逐带部分和在那里发散。

</div>

<div data-mb-solution="para-sol-01-02" data-mb-for="para-01-02">

**1.2　逐对计算三个权重。** 对 $(k,\ell)=(1,7)$，正向比为 $2/8=1/4$，反向比为 $4$，故三个权重是 $(1,0,0)$。于是三个项依次为 $e_8,0,0$。

对 $(k,\ell)=(1,5)$，正向比为 $2/6=1/3$，$\chi(1/3)=2/3$，反向比为 $3$。因此三个项依次为 $\tfrac23e_6,0,\tfrac13e_6$。

对 $(k,\ell)=(N,-N)$，两个权重比均为 $1$，两项低高权重都是零，所有质量落在共振。三个项依次为 $0,0,e_0$，其中 $e_0=1$。

</div>

<div data-mb-solution="para-sol-01-03" data-mb-for="para-01-03">

**1.3　低正则系数消耗的指数。** 对单模 $ce_k$，若 $k\in B_j$，则其 $\mathcal A^\gamma$ 范数恰为 $|c|2^{\gamma j}$，与 $|c|(1+|k|)^\gamma$ 相差至多一个只依赖 $\gamma$ 的倍数。这给出两个输入的一致界。对 $N\ge1$，有 $(1+N)/(1+8N)\le1/4$，故

$$
f_N\prec g_N=(1+N)^{-\alpha}(1+8N)^{-\beta}e_{9N}.
$$

输出的 $\mathcal A^{\alpha+\beta+\delta}$ 范数与 $(1+N)^{-\alpha}(1+8N)^{-\beta}(1+9N)^{\alpha+\beta+\delta}$ 相差至多一个固定倍数。该表达式的量级为 $N^\delta$，因而无界。这个例子只用一对输入频率，就能检测这部分指数的损失。

</div>

<div data-mb-solution="para-sol-01-04" data-mb-for="para-01-04">

**1.4　两个正正则输入。** 两边的 Fourier 系数均绝对可和，所以 $fg$ 的级数可由双和展开，且其系数绝对和至多为

$$
\left(\sum_{k\in\mathbb Z}|f_k|\right)
\left(\sum_{\ell\in\mathbb Z}|g_\ell|\right).
$$

对任意一对 $(k,\ell)$，三个权重严格相加为 $1$。绝对收敛允许逐对拆分与重排，故三项之和给出原函数乘积。命题 1.1 依次给出 $f\prec g\in\mathcal A^\beta$、$g\prec f\in\mathcal A^\alpha$ 和 $f\circ g\in\mathcal A^{\alpha+\beta}$。令 $m=\min(\alpha,\beta)$，三个空间都连续嵌入 $\mathcal A^m$，因此

$$
\|fg\|_m\le C_{\alpha,\beta}\|f\|_\alpha\|g\|_\beta.
$$

</div>

<div data-mb-solution="para-sol-01-05" data-mb-for="para-01-05">

**1.5　正则和等于零。** 每对 $\pm N_j$ 位于 $B_{3j}$，所有 $j$ 的编号互异。每个余弦的两个 Fourier 系数的绝对和等于它的振幅，因此 $\|f_n\|_\alpha=\|g_n\|_{-\alpha}=n^{-1/2}$。对于 $j'>j$，比值

$$
\frac{1+N_{j'}}{1+N_j}\ge\frac{1+8N_j}{1+N_j}>4 ,
$$

所以跨不同 $j$ 的频率对满足 $r=0$。在同一 $j$ 的波内，任意符号组合都满足 $r=1$，故

$$
f_n\circ g_n=\frac1n\sum_{j=1}^n\cos^2(N_jx)
=\tfrac12+\frac1{2n}\sum_{j=1}^n\cos(2N_jx).
$$

$\pm2N_j$ 分别落在不同的 $B_{3j+1}$ 中，故最后一项的 $\mathcal A^0$ 范数等于 $1/(2n)$。极限是常数 $1/2$。每个单频对的零频贡献虽趋向零，但它们都落在同一个零频，数目的增长补回了单项的衰减。

</div>

## 第二章　带增强数据的受控乘积

<div data-mb-solution="para-sol-02-01" data-mb-for="para-02-01">

**2.1　常量的频移与有限余项。** 乘 $e_p$ 将每个频率平移 $p$。因为 $\langle k+p\rangle$ 和 $\langle k\rangle$ 之比在 $(1+|p|)^{-1}$ 与 $1+|p|$ 之间，若输出在 $B_i$，输入带的编号 $j$ 满足 $|i-j|\le 1+\lceil \log_2(1+|p|)\rceil$。由此可把输出带的绝对和用这些 $b_j(f)$ 的有限和控制。乘 $2^{\gamma i}$ 并用 $b_j(f)\le2^{-\gamma j}\|f\|_\gamma$，就得到有限的算子范数。

对题中的三个输入频率，$a$ 的权重是 $\langle1\rangle=2$，而 $\langle1\rangle,\langle7\rangle,\langle-5\rangle$ 分别为 $2,8,6$。对应低高权重是 $0,1,2/3$，故

$$
a\prec\theta=e_8+\tfrac23 e_{-4},\qquad
a\theta=e_2+e_8+e_{-4},\qquad
D_a(\theta)=-e_2-\tfrac13e_{-4}.
$$

频率 $7$ 的权重恰为 $1$，不留下余项。

</div>

<div data-mb-solution="para-sol-02-02" data-mb-for="para-02-02">

**2.2　算一个非零交换子。** 原来的频率权重比是 $\langle1\rangle/\langle6\rangle=2/7$，由 $\chi(2/7)=6/7$ 得 $r(1,6)=1/7$。移频后 $\langle2\rangle/\langle6\rangle=3/7$，$\chi(3/7)=2/7$，所以 $r(2,6)=5/7$。两个反向低高权重都是零。因此

$$
(a\theta)\circ\xi=\tfrac57 e_8,\qquad
a(\theta\circ\xi)=\tfrac17 e_8,\qquad
C_a(\theta,\xi)=\tfrac47 e_8.
$$

在系数公式中只有 $(p,k,\ell)=(1,1,6)$ 一个输入三元组。该系数恰为 $r(2,6)-r(1,6)=4/7$，与展开一致。

</div>

<div data-mb-solution="para-sol-02-03" data-mb-for="para-02-03">

**2.3　控制表达是数据的一部分。** 两组控制系数都给出 $u=a\prec0+0=0$。增强公式中，凡含 $\theta$、$\xi$ 或 $w$ 的一项均为零，只余 $aZ$，所以 $a=0$ 时结果为 $0$，$a=1$ 时结果为 $1$。

用第一章的 $s=\alpha+\beta<0$ 反例，取 $0<\varepsilon<-s$，令 $\theta_N=N^{-\alpha-\varepsilon}\cos(Nx)$、$\xi_N=2N^{\alpha+\varepsilon}\cos(Nx)$。它们分别在 $\mathcal A^\alpha,\mathcal A^\beta$ 中趋向零，而 $Z_N=\theta_N\circ\xi_N$ 在 $\mathcal A^s$ 中趋向 $1$。若用 $a=0$ 逼近，$u_N$ 恒为零。若用 $a=1$，对充分大的 $N$ 有 $1\prec\theta_N=\theta_N$，普通乘积在分布中趋于 $1$。这两列受控表达有相同的极限 $u$，却带着不同的控制系数。

</div>

<div data-mb-solution="para-sol-02-04" data-mb-for="para-02-04">

**2.4　低高权重介于零与一之间。** 新的 $a$ 的非零频率为 $\pm2$，所以与 $\theta=\cos(8x)$ 的低高比为 $3/9=1/3$，权重 $\chi(1/3)=2/3$。与新增高频相比，$\langle2\rangle/\langle N\rangle=3/(N+1)<1/4$。从而

$$
a\prec\theta_N=\tfrac23 a\cos(8x)+N^{-1}a\cos(Nx).
$$

再乘 $\xi_N$，低频部分趋向 $\tfrac23 a\cos^2(8x)+\lambda a$。具体地，交叉部分 $(\tfrac43\lambda N+N^{-1})a\cos(8x)\cos(Nx)$ 的频率离 $N$ 至多 $10$，在 $\mathcal A^{-5/4}$ 中趋零。$2\lambda a\cos^2(Nx)$ 则分成 $\lambda a$ 与在同一范数中趋零的 $\lambda a\cos(2Nx)$。

由于 $\sin(2x)\cos^2(8x)=\tfrac12\sin(2x)+\tfrac14(\sin(18x)-\sin(14x))$，极限中 $\sin(2x)$ 的振幅为 $1/3+\lambda$。普通截断对有限支撑的 $\theta,\xi$ 最终不再改变输入，振幅给出 $1/3$。增强逼近的低频差为 $\lambda\sin(2x)$。

</div>

<div data-mb-solution="para-sol-02-05" data-mb-for="para-02-05">

**2.5　较光滑余项的普通截断。** 对 $f\in\mathcal A^\gamma$、$\delta>0$，只在 $j>J$ 有截断误差。因此

$$
\|P_J f-f\|_{\gamma-\delta}
=\sup_{j>J} 2^{-\delta j}2^{\gamma j}b_j(f)
\le 2^{-\delta(J+1)}\|f\|_\gamma .
$$

选 $0<\delta<\min(\alpha,(3\alpha-2)/2)$。用较低指数 $2\alpha-\delta>0$、$\beta-\delta<0$ 处理两输入，其正则和 $3\alpha-2-2\delta$ 仍为正。于是命题 1.1 对这两个指数适用，三个乘积项都在 $\mathcal A^{\beta-\delta}$ 中连续。由于 $P_Jw\to w$、$P_J\xi\to\xi$ 在这些降低过的范数中成立，对每个 $J$ 的多项式分解取极限，便得到题设三项之和。用原指数和用降低过的指数定义的三项由同一 Fourier 系数公式给出。最后，$\mathcal A^{\beta-\delta}$ 范数收敛蕴含分布收敛。

</div>
