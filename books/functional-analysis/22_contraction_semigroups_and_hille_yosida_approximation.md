# 第二十二章　如果演化只往前走，怎样从预解算子把它造出来

热方程与不可逆输运过程通常仅构成非负时间参数的半群。与酉群不同，此类演化未必存在有界逆算子，但仍可能由无界生成元唯一确定。本章先导出收缩半群生成元预解算子的 Laplace 积分表示，再证明收缩半群的生成定理。

## 22.1　对轨道作 Laplace 积分，得到一步隐式解

设 $X$ 为 Banach 空间。收缩半群是一族有界线性算子 $(T(t))_{t\ge0}$，满足 $T(0)=I$、$T(t+s)=T(t)T(s)$、$\|T(t)\|\le1$。强连续指每个 $x\in X$ 的轨道在 $0$ 右连续；半群性质与收缩界随即给全时段连续。生成元 $A$ 由 $h\downarrow0$ 的强差商定义，$D(A)$ 为存在该极限的向量。与[上一章](21_stone_unitary_groups_and_selfadjoint_generators.md)的酉群不同，这里不需要负时间或逆算子。

**引理 22.1（必要的预解界）。** 对强连续收缩半群，其生成元 $A$ 稠定义且闭。对每个 $\lambda>0$，$\lambda I-A:D(A)\to X$ 双射，且
$$
R_\lambda=(\lambda I-A)^{-1},\qquad
R_\lambda x=\int_0^\infty e^{-\lambda t}T(t)x\,dt,\qquad
\|R_\lambda\|\le1/\lambda .
\tag{22.1}
$$

**证明。** 固定 $a>0$，令 $x_a=a^{-1}\int_0^a T(s)x\,ds$。对 $h>0$，半群律给
$$
\frac{T(h)x_a-x_a}{h}
=\frac1a\left(\frac1h\int_a^{a+h}T(s)x\,ds-\frac1h\int_0^hT(s)x\,ds\right).
$$
由强连续性，右边在 $h\downarrow0$ 时趋于 $(T(a)x-x)/a$，故 $x_a\in D(A)$；再由 $x_a\to x$ 得定义域稠密。对 $x\in D(A)$，用半群性质把差商与 $T(t)$ 交换，得 $T(t)x\in D(A)$ 和 $A T(t)x=T(t)Ax$，并有
$$
T(t)x-x=\int_0^t T(s)Ax\,ds .
\tag{22.2}
$$
在 $t>0$ 时，左导数也由 $T(t-h)(T(h)x-x)/h$ 得到同一极限。若 $x_j\to x$ 且 $Ax_j\to y$，对 (22.2) 取极限后再取零点的右导数，得 $x\in D(A),Ax=y$，故 $A$ 闭。

先按积分式定义 $R_\lambda$，收缩性使积分按范数收敛并给出界。对 $h\ge0$，$T(h)R_\lambda x=e^{\lambda h}\int_h^\infty e^{-\lambda s}T(s)x\,ds$；取右差商得 $AR_\lambda x=\lambda R_\lambda x-x$。对 $x\in D(A)$，对 $e^{-\lambda t}T(t)x$ 求导并从零积分到无穷，因积分上端点的边界项依范数趋于零，得到 $R_\lambda(\lambda I-A)x=x$。两式一起证明双射。由此证明该积分算子就是 $\lambda I-A$ 的双侧逆。

## 22.2　把无界生成元磨平成有界的，再取时间演化极限

**定理 22.2（收缩版 Hille–Yosida）。** 稠定义闭线性算子 $A$ 生成强连续收缩半群，当且仅当对每个 $\lambda>0$，$\lambda I-A$ 双射且其逆满足 $\|(\lambda I-A)^{-1}\|\le1/\lambda$。这样的半群唯一。

**证明。** 必要性是引理 22.1。反之，设这些预解界已知，令
$$
J_\lambda=\lambda R_\lambda,\qquad A_\lambda=A J_\lambda=\lambda(J_\lambda-I).
\tag{22.3}
$$
$J_\lambda$ 为收缩，$A_\lambda$ 是有界的 Yosida 逼近。对 $x\in D(A)$，利用 $R_\lambda(\lambda I-A)x=x$ 得 $J_\lambda x-x=R_\lambda Ax$，故 $J_\lambda\to I$ 在稠密定义域内逐向量成立，再用一致收缩界推广到全空间。同一恒等式还给出 $A_\lambda x=J_\lambda Ax\to Ax$ 对所有 $D(A)$ 中的向量均成立。

用有界指数定义 $T_\lambda(t)=e^{tA_\lambda}$。由 $A_\lambda=\lambda(J_\lambda-I)$，
$$
T_\lambda(t)=e^{-\lambda t}\sum_{j\ge0}\frac{(\lambda t)^j}{j!}J_\lambda^j,
$$
所以 $T_\lambda(t)$ 仍是收缩。预解恒等式 $R_\lambda-R_\mu=(\mu-\lambda)R_\lambda R_\mu$（交换 $\lambda,\mu$ 再写一遍）给各 $R_\lambda$ 互相交换，因此各 $A_\lambda$ 及其指数也交换。对 $x\in D(A)$，固定 $t$ 求导并积分 $s\mapsto T_\lambda(t-s)T_\mu(s)x$，得到
$$
\|T_\lambda(t)x-T_\mu(t)x\|
\le t\,\|(A_\lambda-A_\mu)x\| .
\tag{22.4}
$$
利用交换性可将差算子先作用于原向量，其后两个时间演化算子均为收缩。由 $A_\lambda x\to Ax$，此族对每个定义域内向量在任意紧时间区间上一致满足 Cauchy 条件。利用收缩性和定义域稠密，将该一致 Cauchy 性推广至每个 $x\in X$，记逐向量极限为 $T(t)x$。它仍收缩、强连续；在 $T_\lambda(t+s)=T_\lambda(t)T_\lambda(s)$ 中用强收敛及统一界，可得半群等式。

为核对没有改变生成元，先对 $x\in D(A)$ 积分有界指数的微分式，给 $T_\lambda(t)x-x=\int_0^t T_\lambda(s)A_\lambda x\,ds$。因 $A_\lambda x\to Ax$ 及 $T_\lambda(s)$ 强一致趋于 $T(s)$，取极限得 (22.2)，所以新生成元 $B$ 延拓 $A$。给任意 $x\in D(B)$，取 $y\in D(A)$ 使 $(\lambda I-A)y=(\lambda I-B)x$；已知延拓，等式就是 $(\lambda I-B)(x-y)=0$。由引理 22.1 对 $B$ 得该算子单射，故 $x=y$，于是 $B=A$。若有另一收缩半群 $S$ 生成同一 $A$，对 $x\in D(A)$，仿照上一章的两项差商分解，在 $0<s<t$ 对 $s\mapsto S(t-s)T(s)x$ 求导。因 $T(s)x\in D(A)$ 且 $AT(s)x=T(s)Ax$，两项抵消；轨道在端点连续，所以 $S(t)x=T(t)x$，再用稠密性得唯一。

这里只证明**收缩**版本；对仅有 $\|T(t)\|\le M e^{\omega t}$ 的一般半群，预解判据须另行使用适用于一般半群的预解幂估计。上述论证针对线性算子；(22.3) 不直接适用于非线性近端迭代。

## 22.3　同一个预解还能一步一步逼近真实时间

**推论 22.3（隐式 Euler 的强收敛）。** 若 $T(t)$ 由定理 22.2 生成，则对 $t>0$，
$$
T(t)x=\lim_{n\to\infty}\left(I-\tfrac{t}{n}A\right)^{-n}x .
\tag{22.5}
$$
若 $x\in D(A)$，右边第 $n$ 项与 $T(t)x$ 的范数差至多 $t\|Ax\|/\sqrt n$。

**证明。** 由 (22.1)，$J_\lambda=\int_0^\infty \lambda e^{-\lambda s} T(s)\,ds$。取其 $n$ 次幂，利用半群性质及 Bochner 积分的 Fubini 定理，得到 $J_\lambda^n x=\mathbb E[T(S_n)x]$，其中 $S_n$ 为 $n$ 个独立速率 $\lambda$ 的指数变量之和。令 $\lambda=n/t$，则 $\mathbb E S_n=t$、$\operatorname{Var}S_n=t^2/n$。对任意 $x$，由强连续性，$S_n$ 充分接近 $t$ 时，$T(S_n)x$ 与 $T(t)x$ 的范数差任意小；补事件的概率由 Chebyshev 不等式控制，误差总不超过 $2\|x\|$。故得 (22.5)。若 $x\in D(A)$，(22.2) 及收缩性进一步给 $\|T(s)x-T(t)x\|\le|s-t|\|Ax\|$，于是取期望并用 Cauchy–Schwarz 得所述界。

参数 $\lambda$ 对应于时间步长的倒数：$J_\lambda$ 是方程 $(I-A/\lambda)y=x$ 的解算子。取多个独立指数时间变量之和，其分布在极限中集中于确定时刻 $t$。这与 (22.3) 的有界生成元逼近相容，但属于不同的逼近公式。

## 习题

<div data-mb-exercise="ch22-ex01">

**习题 22.1。** 在 $\ell^2(\mathbb N)$ 上令 $(Ax)_n=-nx_n$，用最大对角定义域。求预解与其准确范数，验证定理 22.2 的条件，再给出生成的半群。

</div>

<div data-mb-exercise="ch22-ex02">

**习题 22.2。** 在上题中计算 $J_\lambda$ 与 $T_\lambda(t)$ 的对角元，证明 $J_\lambda\to I$ 不是算子范数收敛；且对任意 $T>0$，$T_\lambda(t)\to T(t)$ 在 $[0,T]$ 上并非依算子范数一致收敛。

</div>

<div data-mb-exercise="ch22-ex03">

**习题 22.3。** 在 $L^2(0,\infty)$ 上令 $Au=-u'$，定义域为 $H^1(0,\infty)$ 中满足 $u(0)=0$ 的函数。求 $(\lambda I-A)^{-1}$ 并验证收缩预解界；证明它生成的是以零延拓并向右平移的半群。

</div>

<div data-mb-exercise="ch22-ex04">

**习题 22.4。** 在欧氏 $\mathbb R^2$ 中取 $A=\left(\begin{smallmatrix}-1&b\\0&-1\end{smallmatrix}\right)$，$b$ 为实数。求 $e^{tA}$ 何时是收缩半群。说明仅知谱在左半平面为何不够。

</div>

<div data-mb-exercise="ch22-ex05">

**习题 22.5。** 在标量 $A=-I$ 的情形对固定 $t>0$，写出 (22.5) 的第 $n$ 项与准确极限，并展开其差的首阶。比较这一具体误差与推论的一般 $1/\sqrt n$ 上界。

</div>

[本章习题解答](SOLUTIONS.md#第二十二章)
