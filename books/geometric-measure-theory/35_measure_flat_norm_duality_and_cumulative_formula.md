# 第三十五章　连续的点质量如何搬运，一维又如何只看累计差

如果把点质量沿一个区间摊开，每一小份质量仍可以选择搬走或留下，但已不能逐个列成表格。本章将上一章的有限配对推广到任意紧支的零维测度，并且找出一个使平坦范数实际达到的流分解。最后回到直线，在距离不触发弃运时，将最优代价改写成一张累计差曲线下的面积。

## 35.1 用部分耦合取代有限点表

令 $T=\mu-\nu$，其中 $\mu,\nu$ 是共同紧集 $K\subseteq\mathbb R^d$ 上的有限正 Radon 测度，记 $A=\mu(K),B=\nu(K)$。无需假定二者互不相交。取 $\lambda>0$，沿用[第三十四章](34_atomic_flat_norm_and_partial_transport.md)的 $\mathcal F_\lambda$。称 $K\times K$ 上的正测度 $\pi$ 为部分耦合，若两份边缘 $\pi_1,\pi_2$ 分别被 $\mu,\nu$ 支配，即 $\mu-\pi_1,\nu-\pi_2$ 非负。用 $z=\pi(K\times K)$ 表示其总质量，定义
$$
C_\lambda(\pi)= A+B-2z+\lambda\int_{K\times K}|x-y|\,d\pi(x,y).
\tag{35.1}
$$

**定理 35.1（零维平坦范数与部分输运）。** 对任意上述测度，
$$
\mathcal F_\lambda(T)=\min_{\pi} C_\lambda(\pi)
=\max_{\substack{|\varphi|\le1\\\operatorname{Lip}(\varphi)\le\lambda}} T(\varphi).
\tag{35.2}
$$
最优部分耦合存在，且将其输运质量沿线段连接，可以构造出达到平坦范数下确界的紧支正规流分解。

**证明。** 部分耦合集非空（有零计划），总质量不超过 $\min(A,B)$。在紧致度量空间 $K\times K$ 上，统一质量界给弱紧性；边缘支配条件可通过所有非负连续函数测试，因而弱闭。代价 (35.1) 只含有界连续函数的积分与总质量，所以存在一个最小者。

下面将最小值与 $\mathcal F_\lambda$ 对齐。用有限个直径至多 $\varepsilon$ 的 Borel 单元分割 $K$，每个非空单元选一个代表点，将该单元中的质量送到这个点，得到 $\mu_\varepsilon,\nu_\varepsilon$ 与 $T_\varepsilon=\mu_\varepsilon-\nu_\varepsilon$。任一正测度 $\mu$ 向代表点的移动，可把每个 $x$ 到其代表 $p(x)$ 的线段以 $\mu$ 加权，得到质量至多 $\varepsilon A$、边界为 $\mu_\varepsilon-\mu$ 的正规一维流。具体地，对紧支光滑一形式 $\alpha$，在每条线段上积分它再取 $\mu$ 积分；质量界使这个泛函是流，端点公式给边界且它是有限测度。支集包含在 $K$ 的闭凸包里，因而紧。对 $\nu$ 也这样做，两者相减便有
$$
\bigl|\mathcal F_\lambda(T)-\mathcal F_\lambda(T_\varepsilon)\bigr|
\le\mathcal F_\lambda(T-T_\varepsilon)\le\lambda\varepsilon(A+B).
\tag{35.3}
$$

把一份原部分耦合按两端的代表点推前，并不改变已配质量与弃运量，运输距离每单位至多改变 $2\varepsilon$。反向，也可以把任一代表点配对 $z_{ij}$ 送回原集合：对正测度单元 $K_i$ 和负测度单元 $K_j$，把条件概率 $\mu|_{K_i}/\mu(K_i)$ 与 $\nu|_{K_j}/\nu(K_j)$ 作乘积，再乘 $z_{ij}$。零质量单元不可能有非零配对，直接跳过即可。总和的边缘由各行、各列容量保证仍被 $\mu,\nu$ 支配，距离每单位同样至多变 $2\varepsilon$。所以两个配对最优值之差的绝对值至多 $2\lambda\varepsilon\min(A,B)$。由第三十四章的有限等式和 (35.3) 让 $\varepsilon$ 趋零，得到 (35.2) 的第一个等号。

对于同一测试函数类，从代表点近似得到
$$
|T(\varphi)-T_\varepsilon(\varphi)|\le\lambda\varepsilon(A+B),
$$
且界不依赖所选 $\varphi$。故有限公式的测试函数上确界趋向一般测度的上确界，(35.2) 的第二个等号也成立。$K$ 上的测试函数族一致有界、一致连续且在一致范数下闭，故紧；任一满足条件的 $K$ 上函数经 Lipschitz 延拓再截断即可延到全空间。于是这里的上确界也能取到。

最后，对最优 $\pi$ 定义一维流 $S$ 为按 $d\pi(x,y)$ 加权积分从 $y$ 到 $x$ 的线段。和前面的代表点线段一样，质量至多 $\int|x-y|\,d\pi$，边界恰是 $\pi_1-\pi_2$ 且支集紧。取 $R=(\mu-\pi_1)-(\nu-\pi_2)$，就有 $R+\partial S=T$。质量和至多 $C_\lambda(\pi)=\mathcal F_\lambda(T)$，而定义又给反向不等式；因此这个流分解确实达到最小值。

## 35.2 在直线的短区间上，累计差足以算出答案

现在 $K\subset[a,b]\subset\mathbb R$，假定 $T(\mathbb R)=0$。令
$$
F(t)=T((-\infty,t]).
$$
这是有界函数，在区间外为零（单点值不影响下面的积分）。记 $\varphi$ 为任一全空间 Lipschitz 函数，对 $T$ 分部积分有
$$
T(\varphi)=-\int_{\mathbb R}F(t)\varphi'(t)\,dt.
\tag{35.3a}
$$
事实上，从支集右边一个固定点 $c>b$ 向回积分，$\varphi(x)=\varphi(c)-\int_x^c\varphi'(t)\,dt$；对 $T$ 积分后常数项因总质量零消掉，剩下用 Fubini 就是 (35.3a)。

**推论 35.2（短区间累计公式）。** 若 $b-a\le2/\lambda$，则
$$
\mathcal F_\lambda(T)=\lambda\int_a^b |F(t)|\,dt .
\tag{35.4}
$$

**证明。** 公式 (35.3a) 给每个测试函数的读数至多为右端。反向，取函数在 $[a,b]$ 上的导数为 $-\lambda\operatorname{sgn}F$，区间外延拓为常数。它的 Lipschitz 常数至多 $\lambda$，振幅不超过 $\lambda(b-a)\le2$，故整体加一个常数可保证 $|\varphi|\le1$。如此构造的函数在 (35.3a) 中给恰好的右端，结合 (35.2) 完成证明。

**例题 35.3。** 对 $T=\frac12[0]+\frac12[2]-[1]$ 且 $\lambda=1$，$F(t)$ 在 $(0,1)$ 等于 $1/2$，在 $(1,2)$ 等于 $-1/2$，故 $\mathcal F_1(T)=1$。可用 $\varphi(x)=\min(1,|x-1|)$ 读出同一个值。若区间很长，$-\lambda\operatorname{sgn}F$ 的积分可能摆幅超过二，此时不能无条件套用 (35.4)。例如两单位符号相反的点相距十个长度单位，累计绝对值积分是十，但 $\lambda=1$ 的平坦范数只有二；留下两点比长距离搬运便宜。

## 习题

[查看本章题解](SOLUTIONS.md#第三十五章)

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 在直线上，令 $T$ 为 $[0,1]$ 上均匀 Lebesgue 测度减去单位点质量 $[0]$，取 $\lambda=1$。用累计公式算值，再给出达到该值的流分解，写明线段的方向。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 令 $\mu$ 是 $[0,1]$ 上密度 $2$ 的测度，$\nu$ 是 $[a,a+1]$ 上密度 $1$ 的测度。若 $a>1+2/\lambda$，求 $\mathcal F_\lambda(\mu-\nu)$，并证明最优部分耦合只能是零计划。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 在直线上取 $T=[0]+[9]-[19/2]-[20]$、$\lambda=1$。算 $\int |F|$ 和真实的 $\mathcal F_1(T)$。再比较按位置从左到右配对的两个距离，说明为何裁剪掉长距离以后，不能直接继承不弃运时的排序配对。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 设 $T_j,T$ 是支集共同包含在紧集 $K$ 内的带符号测度，$T_j$ 对每个连续测试函数弱收敛到 $T$，且 $\sup_j\mathbf M(T_j)<\infty$。证明对固定 $\lambda>0$，$\mathcal F_\lambda(T_j-T)\to0$。提示：若不收敛，从验证距离的测试函数中抽取一致收敛子列。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 对固定紧支带符号测度 $T$，证明 $\lambda\downarrow0$ 时 $\mathcal F_\lambda(T)$ 趋向 $|T(\mathbb R^d)|$，而 $\lambda\to\infty$ 时趋向 $\mathbf M(T)$。后一个下界可用 Jordan 正负支集中彼此分离的两个紧近似集合来构造测试函数。

</div>
