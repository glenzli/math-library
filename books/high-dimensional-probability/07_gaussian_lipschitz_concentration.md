# 第七章　高斯输入下，按距离变化的统计量如何集中

把一幅测量图的许多独立噪声读数堆成向量后，可以问它的总幅度、多条固定滤波读数的最大值，或者它到某个目标的距离。坐标替换的最大变化可能根本不存在，因为高斯读数没有有界取值范围。但如果把整个输入挪动一小段距离时，统计量只跟着移动有限的倍数，就能得到与这一倍数有关、而不直接含坐标数的尾界。为了看清这个常数从哪里来，本章先让高斯平均逐渐擦掉对初始位置的记忆，再把这个变化过程变成一次熵积分。

## 7.1 用高斯平均让初始位置慢慢消失

令 $\gamma_d$ 为 $\mathbb R^d$ 上的标准高斯律，$G\sim\gamma_d$；内积和范数取欧氏的。对 $t\ge0$，定义 Ornstein–Uhlenbeck 平均
$$
P_t h(x)=\mathbb E\,h(e^{-t}x+\sqrt{1-e^{-2t}}G).
\tag{7.1}
$$
$t=0$ 时 $P_0h=h$，$t$ 很大时初始点 $x$ 的系数趋零。用两个独立的高斯向量作两次这种平均，两份噪声合成为方差 $1-e^{-2(s+t)}$ 的高斯噪声，初始系数为 $e^{-(s+t)}$，所以 $P_sP_t=P_{s+t}$。若输入 $x$ 也按独立的 $\gamma_d$ 随机化，式（7.1）中送入 $h$ 的向量仍有标准高斯律，因此 $\int P_t h\,d\gamma_d=\int h\,d\gamma_d$。

**引理 7.1（平均的微分与分部积分）。** 若 $h$ 为有界 $C^2$ 函数，且一、二阶导数有界，则对 $t>0$，
$$
\nabla P_t h=e^{-t}P_t(\nabla h),\qquad
\partial_t P_t h=L P_t h,\qquad L=\Delta-x\cdot\nabla.
\tag{7.2}
$$
对有界且一二阶导数有界的 $u$ 与有界且一阶导数有界的 $v$，
$$
\int (Lu)v\,d\gamma_d=-\int \nabla u\cdot\nabla v\,d\gamma_d .
\tag{7.3}
$$

**证明。** 对 $x$ 求导可直接给出第一式。写 $a=e^{-t}$，$b=\sqrt{1-e^{-2t}}>0$；对 $t$ 微分时，$a'=-a$、$b'=a^2/b$。应用一维高斯分部积分于每个坐标，可将 $\mathbb E[G\cdot\nabla h(ax+bG)]$ 改写成 $b\,\mathbb E[\Delta h(ax+bG)]$。所以时间导数等于 $-x\cdot\nabla P_t h+a^2P_t(\Delta h)=-x\cdot\nabla P_t h+\Delta P_t h$。在积分号下对 $t$ 求导可先限于任一 $t>0$ 的紧邻域，其中 $b$ 有正下界且被积导数由常数乘 $1+\|G\|$ 支配。式（7.3）则直接把 $\int(\partial_{ii}u)v$ 在第 $i$ 坐标分部积分；在高斯密度上求导后得到补偿项 $+\int x_i(\partial_i u)v\,d\gamma_d$，恰与算子里显写的负项抵消，剩下 $-\int(\partial_i u)(\partial_i v)\,d\gamma_d$。所列的有界性保证高斯边界项消失及各项绝对可积。

## 7.2 熵的变化速度变成梯度的代价

对正函数 $h$，写高斯熵泛函
$$
\operatorname{Ent}_{\gamma_d}(h)
=\int h\log h\,d\gamma_d-
  \left(\int h\,d\gamma_d\right)\log\left(\int h\,d\gamma_d\right).
$$
这里不要求 $\int h\,d\gamma_d=1$；常数函数的熵为零。熵不是方差，但对 $h=e^{\lambda f}$，它正好量出指数矩及其导数之间的差。

**定理 7.2（高斯对数 Sobolev 不等式）。** 假设 $h$ 为 $C^2$ 函数，满足 $0<m\le h\le M<\infty$，并且一、二阶导数有界。则
$$
\operatorname{Ent}_{\gamma_d}(h)\le
  \frac12\int\frac{\|\nabla h\|^2}{h}\,d\gamma_d .
\tag{7.4}
$$

**证明。** 写 $H_t=P_t h$。由式（7.1），同样有 $m\le H_t\le M$，且随 $t\to\infty$，$H_t(x)\to\int h\,d\gamma_d$。用式（7.2）微分，再将 $u=H_t$、$v=1+\log H_t$ 代入式（7.3），得
$$
\frac{d}{dt}\int H_t\log H_t\,d\gamma_d
=-\int\frac{\|\nabla H_t\|^2}{H_t}\,d\gamma_d .
$$
微分所需的支配来自 $m,M$ 与导数有界性，$L H_t$ 至多按 $1+\|x\|$ 增长。对每个 $x$，在式（7.1）所用的概率下做 Cauchy–Schwarz，
$$
\|P_t(\nabla h)\|^2\le (P_t h)\,P_t(\|\nabla h\|^2/h).
$$
和式（7.2）合用后，熵的下降速度至多为 $e^{-2t}\int \|\nabla h\|^2/h\,d\gamma_d$；其中用到了 $\gamma_d$ 在 $P_t$ 下不变。将时间导数在正的有限区间积分，两端再分别趋于 $0$ 与无穷。由 $H_t$ 处处的极限和常数支配，两端的熵差就是 $\operatorname{Ent}_{\gamma_d}(h)$。最后 $\int_0^\infty e^{-2t}\,dt=1/2$，得到式（7.4）。

## 7.3 在指数矩里消掉一次导数

**定理 7.3（高斯 Lipschitz 集中）。** 若 $f:\mathbb R^d\to\mathbb R$ 满足 $|f(x)-f(y)|\le B\|x-y\|$，则对每个实数 $\lambda$，
$$
\mathbb E\exp\big(\lambda(f(G)-\mathbb E f(G))\big)
\le \exp(\lambda^2 B^2/2).
\tag{7.5}
$$
特别地，当 $B>0$ 且 $u>0$ 时，上尾概率至多 $e^{-u^2/(2B^2)}$，双侧尾概率至多 $2e^{-u^2/(2B^2)}$；当 $B=0$ 时变量恒定。

**证明。** 先假设 $f$ 有界、$C^2$，并且一、二阶导数有界。写 $\psi(\lambda)=\log\mathbb E e^{\lambda f(G)}$。把 $h=e^{\lambda f}$ 代入式（7.4），将两边除以 $\mathbb Ee^{\lambda f}$；由于 $\|\nabla f\|\le B$，
$$
\lambda\psi'(\lambda)-\psi(\lambda)\le \lambda^2 B^2/2 .
$$
当 $\lambda>0$，左边除以 $\lambda^2$ 等于 $(\psi(\lambda)/\lambda)'$，其积分起点是 $\lim_{\lambda\downarrow0}\psi(\lambda)/\lambda=\mathbb E f(G)$。积分后得 $\psi(\lambda)-\lambda\mathbb Ef(G)\le\lambda^2 B^2/2$。负 $\lambda$ 改用 $-f$ 得到。

对一般 Lipschitz 的 $f$，先截断到 $[-k,k]$，再与非负的光滑单位质量核卷积，核支撑在半径 $1/k$ 的球中。截断和对平移作平均都不放大 Lipschitz 常数；所得 $f_k$ 有界、光滑、各阶导数对单个 $k$ 有界，且与截断函数的差至多 $B/k$，故逐点收敛到 $f$。一致有 $|f_k(x)|\le|f(0)|+B\|x\|+B$。对任一固定实 $\lambda$，$e^{|\lambda|B\|G\|}$ 可积，因为 $c\|G\|\le \|G\|^2/4+c^2$，高斯密度仍能吸收平方项。因此可对均值与指数均值分别用支配收敛，得到式（7.5）。最后 Chernoff 法取 $\lambda=u/B^2$，双尾再加上 $-f$ 的同一上尾界。

若 $Y=b+AG$ 而不是标准高斯，对 $f(Y)$ 使用定理前，先把函数写成 $x\mapsto f(b+Ax)$；它的 Lipschitz 常数至多 $B\|A\|_{\rm op}$。例如当所有坐标几乎都由同一个高斯输入推动时，不能只看每个坐标的方差就假装这些观测互相独立。在线性读数 $f(y)=v^\top y$ 的特例，实际常数是 $\|A^\top v\|$，还可以比统一的算子范数界更小。

## 7.4 平均梯度也能单独给一个方差界

**命题 7.4（高斯 Poincaré 不等式）。** 若 $f$ 为 $C^2$ 函数且 $f$ 与一、二阶导数均至多多项式增长，则
$$
\operatorname{Var}(f(G))\le\mathbb E\|\nabla f(G)\|^2 .
\tag{7.6}
$$

**证明。** 先取有界且一二阶导数有界的 $f$。按式（7.2）、（7.3）求导，
$\frac{d}{dt}\int (P_t f)^2d\gamma_d=-2\int\|\nabla P_t f\|^2d\gamma_d$。初态是 $\int f^2d\gamma_d$；由 $P_t f$ 收敛到常数 $\int f\,d\gamma_d$ 和有界收敛，末态是均值平方。再用 Jensen 与高斯律在 $P_t$ 下不变，得 $\int\|\nabla P_t f\|^2d\gamma_d\le e^{-2t}\int\|\nabla f\|^2d\gamma_d$。积分乘二得到式（7.6）。对多项式增长情形，用光滑截断 $\chi(x/R)f(x)$，其中 $0\le\chi\le1$、$\chi=1$ 于单位球、$\chi=0$ 于半径 $2$ 的球外。令 $R\to\infty$，函数和梯度逐点收敛并统一按某个多项式控制；标准高斯有所有多项式矩，所以二者在 $L^2(\gamma_d)$ 中收敛，方差界随之保留。

式（7.6）只平均局部梯度，不要求全局最坏梯度有界。比如 $f(x)=\|x\|^2$ 不是 Lipschitz 函数，直接套式（7.5）没有依据，但式（7.6）给方差上界 $4d$，和真实值 $2d$ 是同一个量级。方差界也不意味着平方范数有任意参数的次高斯指数矩；第四章中针对平方项的指数矩才需要额外限制参数范围。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 令 $a\in\mathbb R^d$，$f(x)=a^\top x$。直接求式（7.5）的左边，并计算 $h(x)=e^{\lambda a^\top x}$ 的高斯熵与式（7.4）右边，核对常数。注意这个 $h$ 一般不满足定理 7.2 的有界性，应直接做计算。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 令 $R=\|G\|$。不计算它的密度，证明 $\operatorname{Var}R\le1$、$\sqrt{d-1}\le\mathbb ER\le\sqrt d$。再给出以 $\mathbb ER$ 为中心的尾界，并给一个关于 $\sqrt d+u$ 的上尾界。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 令 $f(x)=\max_{j\le m}(a_j^\top x)$，其中 $m\ge2$，$\max_j\|a_j\|=B>0$。证明 $f$ 是 $B$-Lipschitz，且 $\mathbb E f(G)\le B\sqrt{2\log m}$。推得 $\mathbb P(f(G)\ge B\sqrt{2\log m}+u)\le e^{-u^2/(2B^2)}$。不要假设这些线性读数彼此独立。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 设 $c_i$ 为实数，$f(x)=\sum_i c_i(x_i^2-1)$。求真实方差与式（7.6）的上界。若某个 $c_i\ne0$，说明为什么不能得到所有正负参数上的式（7.5）型界。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 设 $V,\varepsilon_1,\ldots,\varepsilon_n$ 是独立标准高斯，$0\le\rho\le1$，令 $Y_i=\sqrt\rho\, V+\sqrt{1-\rho}\,\varepsilon_i$。把样本均值看作关于这些独立输入的函数，找出它的 Lipschitz 常数并确定真实方差。解释 $\rho>0$ 时为什么不能用 $1/\sqrt n$ 作为统一尺度。

</div>
