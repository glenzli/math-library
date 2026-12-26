# 第二章　Prüfer 相位与 Dirichlet 振荡定理

从左端以单位通量出发，解在某些参数下正好在右端归零。直接观察右端值只得到一个会反复变号的函数，容易漏掉中间探到的节点。把解的值和通量看成平面中的一个向量，向量每转过一个半圈就记录一个零。这样，寻找右端零点的参数问题就变成对一个连续相位的计数。

## 2.1 让极角沿区间连续走下去

沿用[第一章](01_regular_problems_and_green_identity.md)的 $a,b,p,q,w$，两端取 Dirichlet 条件。对任意实 $\lambda$，记 $u_\lambda$ 为从 $u_\lambda(a)=0$、$(p u_\lambda')(a)=1$ 出发的初值解，令 $z_\lambda=p u_\lambda'$、$Q_\lambda=\lambda w-q$。引理 1.1 保证它在全区间有定义。系数和初值都是实的，由初值唯一性，解也为实。向量 $(u_\lambda,z_\lambda)$ 在任何一点都不能同时归零，因为这会由同一引理推出整条轨迹为零。

取相位约定为 $u_\lambda=R_\lambda\sin\theta_\lambda$、$z_\lambda=R_\lambda\cos\theta_\lambda$，其中 $R_\lambda>0$，起点取 $R_\lambda(a)=1$、$\theta_\lambda(a)=0$。以这个约定，相位增加一个 $\pi$ 会经过一次 $u_\lambda=0$。

<a id="sl-pruefer-phase-branch"></a>

**命题 2.1（Prüfer 选支）。** 存在唯一的、从 $0$ 出发的连续实相位 $\theta_\lambda$，它满足

$$
\theta_\lambda'=F_\lambda(x,\theta_\lambda),\qquad
F_\lambda(x,\theta)=p(x)^{-1}\cos^2\theta+Q_\lambda(x)\sin^2\theta. \tag{2.1}
$$

每个 $x$ 处，$u_\lambda(x)=0$ 当且仅当 $\theta_\lambda(x)\in\pi\mathbb Z$。到达任一这样的水平线时，相位导数是 $1/p(x)>0$。

**证明。** 对固定 $\lambda$，$F_\lambda$ 对 $x$ 连续、对角度全局有界且全局 Lipschitz。事实上它及其角度偏导数只由 $p^{-1},Q_\lambda$ 和有界的三角函数相乘得到。若分别取有界常数 $B,L$，从 $\theta^{[0]}=0$ 反复定义 $\theta^{[j+1]}(x)=\int_a^x F_\lambda(t,\theta^{[j]}(t))\,dt$，则相邻两项的差依次至多为 $B L^j(x-a)^{j+1}/(j+1)!$。这组界可求和，故迭代一致收敛，并由积分方程给出 $C^1$ 解。相同初值的两解之差由反复积分估计至多为其一致范数乘 $L^j(b-a)^j/j!$，所以相同。

由此相位定义正函数

$$
R_\lambda(x)=\exp\left(\int_a^x(p(t)^{-1}-Q_\lambda(t))\sin\theta_\lambda(t)\cos\theta_\lambda(t)\,dt\right).
$$

求导并代 (2.1)，可核对 $U=R_\lambda\sin\theta_\lambda$、$Z=R_\lambda\cos\theta_\lambda$ 满足 $U'=Z/p$、$Z'=-Q_\lambda U$。例如在 $U'$ 中乘 $\sin\theta_\lambda$ 的半径导数项含 $p^{-1}-Q_\lambda$，与 $F_\lambda\cos\theta_\lambda$ 中的 $Q_\lambda$ 部分相消，留下 $Z/p$。初值为 $(0,1)$，故 $(U,Z)=(u_\lambda,z_\lambda)$。若另取连续相位表示同一个非零向量，其正半径必为向量长度，两相位之差必为 $2\pi$ 的整数倍。连续性使这个整数常值，起点为零则它只能为零。这解释了选支的唯一性。最后 $R_\lambda>0$ 给出零点判据，在整数倍 $\pi$ 代入 (2.1) 得导数正值。$\square$

相位在水平线 $k\pi$ 上只能朝上通过。它也可以在两条相邻水平线之间回转，因为 (2.1) 的第二项可能为负。因此，计节点时只用水平线上的方向，不预先要求整条相位在 $x$ 上单调。

## 2.2 增大参数怎样推高右端相位

<a id="sl-pruefer-parameter-monotonicity"></a>

**命题 2.2（参数单调）。** 对任意 $x\in(a,b]$，$\lambda\mapsto\theta_\lambda(x)$ 连续且严格递增。

**证明。** 令 $\lambda_2>\lambda_1$，写 $\theta_i=\theta_{\lambda_i}$、$D=\theta_2-\theta_1$。把相位方程之差拆成同参数的角度差和同角度的参数差，有

$$
D'(x)=c(x)D(x)+(\lambda_2-\lambda_1)w(x)\sin^2\theta_1(x),
$$

其中 $c(x)=\int_0^1\partial_\theta F_{\lambda_2}(x,\theta_1(x)+rD(x))\,dr$ 连续。这一表达式对 $D(x)=0$ 也有意义。由于 $D(a)=0$，积分因子给出

$$
D(x)=(\lambda_2-\lambda_1)\int_a^x \exp\left(\int_s^x c(t)\,dt\right)w(s)\sin^2\theta_1(s)\,ds. \tag{2.2}
$$

被积函数非负，并且在 $a$ 右方的某个小区间严格为正，因为 $\theta_1(a)=0$、$\theta_1'(a)>0$ 且 $w>0$。因此对每个 $x>a$ 都有 $D(x)>0$。若把参数限制在一个固定的紧实区间，角度偏导数有一个与角度和参数都无关的上界 $K$，所以

$$
|D(x)|\le |\lambda_2-\lambda_1|\,\|w\|_\infty(b-a)e^{K(b-a)}.
$$

交换两参数也成立，这给出连续性。$\square$

## 2.3 相位何时走完第 $n$ 个半圈

<a id="sl-dirichlet-oscillation-theorem"></a>

**定理 2.3（正规 Dirichlet 振荡）。** 在第一章的正规系数假设下，两端 Dirichlet 问题的全部特征值为严格递增的实序列

$$
\lambda_1<\lambda_2<\cdots,\qquad \lambda_n\longrightarrow+\infty.
$$

它们由 $\theta_{\lambda_n}(b)=n\pi$ 确定。第 $n$ 个特征值的非零实特征函数在 $(a,b)$ 内恰有 $n-1$ 个零。每个零都是简单零。

**证明。** 先检查相位在空间中的过线。在 $a$ 处由 $\theta_\lambda'(a)>0$，相位向正侧开始。同一个水平 $k\pi$ 不能被命中两次。假设它第一次命中后还有下一次，先在第一次命中稍右方取一个相位已严格在该水平上方的点，再取此后首次回到水平的时刻。该时刻左边的相位值高于这一水平，左导数不可能严格为正，与命题 2.1 矛盾。特别地，相位在 $x>a$ 恒为正，并且达到任何 $k\pi$ 后在后续区间都处于其上方。若 $\theta_\lambda(b)=n\pi$，则介值定理给出恰好需要经过的内部水平 $\pi,\ldots,(n-1)\pi$，各一次。再用零点判据及定理 1.3 的简单性结论，得到节点数。

其次，取 $\lambda\le\min(q/w)$，则 $Q_\lambda\le0$。令 $d(x)=\theta_\lambda(x)-\pi/2$。将右端与角度恒为 $\pi/2$ 的值比较，有 $d'=c(x)d+Q_\lambda(x)$，其中连续的 $c$ 由同命题 2.2 一样的角度积分给出。初值 $d(a)=-\pi/2$，而非齐次项非正。积分因子公式因此给 $d(x)<0$，特别地 $\theta_\lambda(b)<\pi/2$。

再取足够大的 $\lambda>0$，令 $\omega=\sqrt{\lambda\min w-\|q\|_\infty}>0$，故 $Q_\lambda\ge\omega^2$。把通量缩放成 $\widetilde z=z_\lambda/\omega$，方程变为

$$
u_\lambda'=\frac{\omega}{p}\widetilde z,\qquad
\widetilde z'=-\frac{Q_\lambda}{\omega}u_\lambda.
$$

对这组变量重复命题 2.1 的构造，角度 $\psi$ 从 $\psi(a)=0$ 出发，初始半径为 $1/\omega$。其微分方程为

$$
\psi'=\frac{\omega}{p}\cos^2\psi+\frac{Q_\lambda}{\omega}\sin^2\psi
\ge\omega\min\{1,1/\max p\}.
$$

因此 $\psi(b)$ 随 $\lambda$ 增大而无穷增大。每当 $\psi$ 穿过一个正整数倍 $\pi$，同一个 $u_\lambda$ 就有一个新的零点。原相位 $\theta_\lambda$ 因此也过越来越多的整数倍水平线，并且不从已过水平线返回，故 $\theta_\lambda(b)$ 无上界。

由命题 2.2，右端相位对参数连续严格递增。由小参数时的上界与大参数时的无界性，每个 $n\pi$、$n\ge1$ 都由唯一的参数 $\lambda_n$ 达到。所有实 Dirichlet 特征值都在此列中，因为归一初值解决定全部满足左端条件的解，而右端归零等价于正整数倍相位。由定理 1.3，任何特征值都是实的，且非零实特征函数是归一解的常数倍。如果 $\lambda_n$ 有有限上界，参数单调性会迫使 $n\pi$ 也有有限上界，矛盾。$\square$

**例 2.4。** 当 $p=w=1$、$q=0$ 且 $\lambda>0$ 时，取 $\omega=\sqrt\lambda$ 的通量缩放，恰有 $\psi'=\sqrt\lambda$。所以 $\psi(x)=\sqrt\lambda(x-a)$。右端第 $n$ 个过零参数为 $(n\pi/(b-a))^2$，内部的过零位置为 $a+j(b-a)/n$，$1\le j<n$。常系数让缩放相位均速转动；变系数下，证明只需跟踪它经过多少条水平线。

## 习题

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 仍取 $p=w=1$、$q=0$。当 $\lambda<0$，用双曲函数写出归一解 $u_\lambda$，并计算在 $a$ 处选零起始支的原相位 $\theta_\lambda$。说明它为何无法在 $b$ 达到 $\pi$，再求 $\lambda=0$ 时的相位。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 对正规 Dirichlet 问题，把 $q$ 改为 $q+Cw$，其中 $C$ 为实常数。给出新旧问题的相位关系，并求每个编号的特征值以及对应的特征空间怎样改变。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 给定同一个 $p,w$ 与两个连续实势 $q_1\le q_2$。证明对同一个 $\lambda$，较小势的右端相位不小于较大势的右端相位，因此 $\lambda_n(q_1)\le\lambda_n(q_2)$。若 $q_1<q_2$ 在某个非空开区间上成立，证明所有这些不等式严格。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 固定实阈值 $\Lambda$。用 $\theta_\Lambda(b)/\pi$ 写出严格小于 $\Lambda$ 的特征值个数及小于等于 $\Lambda$ 的个数。分别用 $\theta_\Lambda(b)=5\pi/2$ 和 $\theta_\Lambda(b)=3\pi$ 核对两式。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 设 $p=w=1$，$q$ 是任意实连续势。用练习 2.3 和常势的解证明

$$
\min q+\left(\frac{n\pi}{b-a}\right)^2\le\lambda_n(q)\le\max q+\left(\frac{n\pi}{b-a}\right)^2.
$$

说明 $q$ 非常值时两条不等式能否取到等号。

</div>

[本章习题解答](SOLUTIONS.md#第二章)
