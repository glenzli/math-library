# 第八章　截下有限个波，怎样构造真正的二维黏性流

第五章的涡量耗散有一个关键用途：就算不断增加可参与运动的傅里叶频率，截断流的涡量仍不会超过初值。这样，低频可以逐个取极限，高频的能量尾巴也不会把极限带走。本章把这条直觉变成无体力二维周期流的存在证明；初始速度只要求一阶导数平方可积，不预设已经有光滑解。

## 8.1 先消掉压力，再截取频率

在 $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ 上沿用归一化面积与涡量 $\omega=\partial_xu_2-\partial_yu_1$，记 $\|f\|_{H^s}^2=\sum_k(1+|k|^2)^s|\widehat f(k)|^2$。以下 $L^p(0,T;H^s)$ 中，第一个指数测时间，空间由 $H^s$ 测量。令 $P$ 把向量场投到无散场：在 $k\ne0$ 时用矩阵
$$
P(k)=I-\frac{kk^{\mathsf T}}{|k|^2},
$$
而 $P(0)=I$，保留平均速度。再令 $S_N$ 截取 $|k|\le N$ 的傅里叶系数，$\Pi_N=S_NP$。两个投影都自伴，并和常系数空间微分交换；梯度被 $P$ 消掉，$P$ 不改变旋度。

固定黏度 $\nu>0$、实值无散初始速度 $u^{\rm in}\in H^1$。在 $\Pi_N$ 的有限维实值像空间内解
$$
\partial_t u_N+\Pi_N((u_N\cdot\nabla)u_N)=\nu\Delta u_N,
\qquad u_N(0)=S_Nu^{\rm in}.
\tag{8.1}
$$
这是多项式向量场给出的常微分方程，先有独一的局部解。实值条件由采用共轭对称的系数空间保持；均值 $m$ 来自初始资料，因为 $(u_N\cdot\nabla)u_N=\operatorname{div}(u_N\otimes u_N)$ 的空间平均值是零。

## 8.2 截断仍保留两条耗散账

**命题 8.1（不随截断增大的估计）。** 记 $\omega_N=\operatorname{curl}u_N$。式 (8.1) 的解存在于所有 $t\ge0$，并满足
$$
\frac12\frac{d}{dt}\|u_N\|_2^2=-\nu\|\nabla u_N\|_2^2,\qquad
\frac12\frac{d}{dt}\|\omega_N\|_2^2=-\nu\|\nabla\omega_N\|_2^2 .
\tag{8.2}
$$
在每个有限时间区间上，$u_N$ 一致有界于 $L^\infty(0,T;H^1)$ 和 $L^2(0,T;H^2)$，$\partial_t u_N$ 一致有界于 $L^2(0,T;L^2)$。

**证明。** 用 $u_N$ 和动量方程配对，可将 $\Pi_N$ 移到 $u_N$ 上，从而去掉。输运配对是周期散度的平均，等于零。取旋度后，$\omega_N$ 满足 $\partial_t\omega_N+S_N(u_N\cdot\nabla\omega_N)=\nu\Delta\omega_N$，用了二维恒等式 $\operatorname{curl}((u_N\cdot\nabla)u_N)=u_N\cdot\nabla\omega_N$。用 $\omega_N$ 配对时 $S_N$ 也可移去，便得第二式。第一式控制有限维坐标，排除有限时逃向无穷，所以每个截断解可以全局继续。

第四章的频率公式给出 $\|\nabla u_N\|_2=\|\omega_N\|_2$ 与 $\|\Delta u_N\|_2=\|\nabla\omega_N\|_2$。积分 (8.2) 并加入均值所在的零频项即可控制两个空间范数。最后，傅里叶级数和 Cauchy–Schwarz 给出
$$
\|f\|_\infty\le C_\infty\|f\|_{H^2},
\qquad C_\infty^2=\sum_{k\in\mathbb Z^2}(1+|k|^2)^{-2}<\infty .
\tag{8.3}
$$
这和 $L^2$ 投影收缩性一起给出
$$
\|\partial_tu_N\|_2
\le \nu\|\Delta u_N\|_2+C_\infty\|u_N\|_{H^2}\|\nabla u_N\|_2.
$$
右端第一项以及第二项中的 $H^2$ 范数都在时间上平方可积，末因子对所有时刻有统一上界，所以时间导数的估计也成立。

截断抛掉了若干非线性产生的频率，但没有抛掉两个配对恒等式。正是这个位置选对了，后面才有对所有截断共同有效的界。

## 8.3 低频和尾部各自取极限

**定理 8.2（二维周期黏性流的构造）。** 以上述初值和黏度，存在一个全局实值无散速度 $u$，对所有 $T>0$ 有
$$
u\in C([0,T];L^2)\cap L^\infty(0,T;H^1)\cap L^2(0,T;H^2),
\qquad \partial_tu\in L^2(0,T;L^2).
\tag{8.4}
$$
它在 $L^2$ 中取到初始值 $u^{\rm in}$，并满足 $\partial_tu+P((u\cdot\nabla)u)=\nu\Delta u$。

**证明。** 先固定 $T$。对任一频率，时间导数的统一 $L^2$ 界给出傅里叶系数的一致 $1/2$-Hölder 时间模；系数本身也一致有界。依 Arzelà–Ascoli 选子列，再对可数频率作对角化，可使每个固定频率在 $[0,T]$ 一致收敛。它们共同给出强的 $C([0,T];L^2)$ 收敛，因为
$$
\sup_{0\le t\le T}\|(I-S_K)u_N(t)\|_2
\le K^{-1}\sup_t\|\nabla u_N(t)\|_2\qquad(K\ge1).
\tag{8.5}
$$
先给误差一个截断无关的尾部界，再在有限多低频上令 $N$ 走向无穷，便得到 Cauchy 性。初值和无散性在这个极限下保留。用同样的逐频率极限和 Fatou 引理可保留 $L^\infty H^1$ 界；$L^2H^2$ 与 $\partial_tu\in L^2L^2$ 则由 Hilbert 空间弱紧性及分布导数的唯一性保留。

要通过真正的非线性，用强 $L^2$ 收敛得到
$$
\|u_N\otimes u_N-u\otimes u\|_1
\le(\|u_N\|_2+\|u\|_2)\|u_N-u\|_2\longrightarrow0
$$
且在时间上是一致的。将 (8.1) 与任意紧支时间、平滑空间的无散测试场 $\phi$ 配对，用分部积分把输运项改写为与 $\nabla S_N\phi$ 的配对；后者一致趋近 $\nabla\phi$。故极限满足投影方程的分布形式。因为 (8.3) 与 (8.4) 使 $(u\cdot\nabla)u\in L^2(0,T;L^2)$，方程也在这个空间里成立。最后对 $T=1,2,\ldots$ 取嵌套子列再对角化，各有限区间得到相同的限制，合成全局解。

这一构造只需先保住 $C([0,T];L^2)$；它没有直接给出 $H^1$ 中连续，也没有直接证明不同子列给出同一结果。下一章用方程本身解决这两点。周期问题的另一种经典傅里叶构造可以和 [Mattingly 与 Sinai 的论文](https://arxiv.org/abs/math/9903042) 对照。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在 $k=(3,4)$ 处把系数 $(1,2)$ 分解成 $P(k)$ 的无散部分和梯度方向部分；直接核对两者正交。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 取 $u^{\rm in}=(a\sin(3y),0)$。分别写出 $N<3$ 与 $N\ge3$ 时的截断解，并在非零情形核对涡量平方等式 (8.2)。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 设流函数 $\psi=\cos x+\cos(2y)$，令 $u=(-\partial_y\psi,\partial_x\psi)$。求 $u\cdot\nabla\omega$；解释为何该项不为零，但它的 $S_2$ 截断为零。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 用 $f_N=\sin(Nx)/N$ 验证 $H^1$ 一致有界可以允许 $L^2$ 高尾部消失，却不保证 $H^1$ 强收敛。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 设 $u_N=(0,\sin(Nx))$，证明 $u_N$ 在 $L^2(\mathbb T^2)$ 弱趋于零，但 $u_N\otimes u_N$ 与常矩阵 $e_2\otimes e_2$ 的积分配对并不趋零。说明它反映了构造中的哪个问题。

</div>
