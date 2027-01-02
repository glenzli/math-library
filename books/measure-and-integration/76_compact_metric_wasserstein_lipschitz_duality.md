# 第七十六章　紧度量空间上的 Wasserstein 距离与 Kantorovich–Rubinstein 对偶

有限运输对偶通过凸锥分离获得。为了比较连续分布，本章在紧度量空间上建立同一 Lipschitz 单势公式。关键是共同离散化的误差随网格半径消失，有限运输矩阵的每个单元质量又能通过条件分布提升为真正的耦合。由此得到的距离与通常的弱收敛完全相容。 这把最优运输中的样本距离与测度论中的连续测试函数统一在同一个框架内。

## 76.1 运输成本及有限近似

设 $(M,d)$ 为非空紧度量空间，$\mu,\nu$ 为 Borel 概率测度，记 $\Pi(\mu,\nu)$ 为 $M\times M$ 上具有这两份边缘的 Borel 概率测度集合。定义

$$
W_1(\mu,\nu)=\inf_{\pi\in\Pi(\mu,\nu)}
\int_{M\times M}d(x,y)\,d\pi(x,y).
$$

耦合集合非空（乘积测度即为一个元素），成本有限，因为紧空间直径有限。实际上最小值能达到：紧度量空间的概率测度族弱序列紧（可由连续函数空间可分性、对可数稠密测试抽取对角子列、Riesz 表示定理得到）。对任何趋近下确界的耦合列，取弱收敛子列。连续边缘投影保持弱收敛，故极限边缘仍为 $\mu,\nu$；成本连续有界，积分收敛至下确界。

固定 $\delta>0$，取有限 $\delta$-网点 $z_1,\ldots,z_N$，使每个 $x\in M$ 至少有一个 $d(x,z_i)\le\delta$。按第一个满足该条件的编号归入单元 $A_i$，得到不交的 Borel 分割。写 $P(x)=z_i$ 若 $x\in A_i$，则 $d(x,Px)\le\delta$。离散边缘 $\mu_\delta=P_\#\mu,\nu_\delta=P_\#\nu$ 放在同一个有限网点集上。

对任意原空间耦合 $\pi$，$(P,P)_\#\pi$ 是离散耦合，且

$$
|d(Px,Py)-d(x,y)|\le d(x,Px)+d(y,Py)\le2\delta.
$$

取原耦合的下确界，得到 $W_1(\mu_\delta,\nu_\delta)\le W_1(\mu,\nu)+2\delta$。

反过来，记 $a_i=\mu(A_i),b_j=\nu(A_j)$，设 $\gamma$ 为离散最优矩阵。对 $a_i>0,b_j>0$ 定义归一化限制 $\mu_i(E)=\mu(E\cap A_i)/a_i$、$\nu_j(E)=\nu(E\cap A_j)/b_j$。矩阵中 $\gamma_{ij}>0$ 只可能出现在这种情形。构造

$$
\pi=\sum_{\gamma_{ij}>0}\gamma_{ij}\,\mu_i\otimes\nu_j.
$$

它的第一边缘为 $\sum_i a_i\mu_i=\mu$（零质量单元不参与求和），第二边缘同理为 $\nu$。在相应单元乘积上 $d(x,y)\le d(z_i,z_j)+2\delta$，故

$$
W_1(\mu,\nu)\le\int d\,d\pi
\le W_1(\mu_\delta,\nu_\delta)+2\delta.
$$

两式结合即离散化的双向误差界

$$
|W_1(\mu,\nu)-W_1(\mu_\delta,\nu_\delta)|\le2\delta.
$$

## 76.2 从有限对偶到紧空间

记 $\operatorname{Lip}_1(M)$ 为 $\lvert f(x)-f(y)\rvert\le d(x,y)$ 的所有实函数。设

$$
D(\mu,\nu)=\sup_{f\in\operatorname{Lip}_1(M)}
\left(\int f\,d\mu-\int f\,d\nu\right).
$$

对任意耦合，积分差是 $\int(f(x)-f(y))d\pi\le\int d(x,y)d\pi$，所以 $D\le W_1$。要证明反向，取离散问题的最优 $1$-Lipschitz 势 $f_\delta$，由上一章存在。将其延拓至整个空间：

$$
F_\delta(x)=\min_i\{f_\delta(z_i)+d(x,z_i)\}.
$$

有限最小值保持 $1$-Lipschitz 性；对每个网点 $z_j$，每项均 $\ge f_\delta(z_j)$（由离散 Lipschitz 关系），而 $i=j$ 时恰等于该值。故延拓保持原网点取值。又 $|F_\delta(x)-f_\delta(Px)|\le\delta$，因此

$$
\begin{aligned}
D(\mu,\nu)
&\ge\int F_\delta\,d\mu-\int F_\delta\,d\nu\\
&\ge\int f_\delta\,d\mu_\delta-\int f_\delta\,d\nu_\delta-2\delta\\
&=W_1(\mu_\delta,\nu_\delta)-2\delta
\ge W_1(\mu,\nu)-4\delta .
\end{aligned}
$$

让 $\delta\downarrow0$ 即得 Kantorovich–Rubinstein 公式

$$
\boxed{W_1(\mu,\nu)=
\sup_{\operatorname{Lip}(f)\le1}\left(\int f\,d\mu-\int f\,d\nu\right).}
$$

上确界还能达到。固定基点 $z_0$，可将势均归一化为 $f(z_0)=0$，不改变积分差。归一化族一致有界且等度连续，按 Arzelà–Ascoli 定理在一致范数下相对紧；又是闭族，故紧。积分差关于一致范数连续，于是最大值存在。由于势族关于取负封闭，也可将目标值改写为绝对积分差的最大值。

## 76.3 距离公理和弱收敛

非负性来自原问题，且当 $\mu=\nu$ 时对角耦合使成本为零。若 $W_1=0$，取已证存在的最优耦合 $\pi$，由 $d\ge0$ 和积分为零可知 $d(x,y)=0$ 几乎处处，即 $x=y$ 几乎处处，因而两边缘相等。对称性来自转置耦合或势函数取负。对第三份概率测度 $\lambda$ 和任意 $1$-Lipschitz 势，

$$
\int f\,d(\mu-\lambda)
=\int f\,d(\mu-\nu)+\int f\,d(\nu-\lambda)
\le W_1(\mu,\nu)+W_1(\nu,\lambda).
$$

取最大值，证明三角不等式。这使 $W_1$ 成为紧度量空间上 Borel 概率测度集合的真正距离。

再证明它产生的收敛恰好为弱收敛。若 $W_1(\mu_k,\mu)\to0$，对任一连续实 $h$，取其一致连续模 $\omega_h(\eta)=\sup_{d(x,y)\le\eta}|h(x)-h(y)|$。由最优耦合及 Markov 不等式，

$$
\left|\int h\,d(\mu_k-\mu)\right|
\le \omega_h(\eta)+2\|h\|_\infty
\frac{W_1(\mu_k,\mu)}{\eta}\quad(\eta>0).
$$

先令 $k\to\infty$，再令 $\eta\downarrow0$，即得弱收敛。

反过来，若 $\mu_k\Rightarrow\mu$，固定 $\epsilon>0$。归一化的 $1$-Lipschitz 族在一致范数下紧，可以用有限个族内函数 $f_1,\ldots,f_m$ 作 $\epsilon$-网。每个 $f$ 有一项满足 $\|f-f_j\|_\infty\le\epsilon$，故

$$
\left|\int f\,d(\mu_k-\mu)\right|
\le\max_j\left|\int f_j\,d(\mu_k-\mu)\right|+2\epsilon.
$$

取全族最大值，第一个右端因有限性与弱收敛而趋于零。再令 $\epsilon\downarrow0$ 即得 $W_1(\mu_k,\mu)\to0$。

紧性在这里不能随意删去。例如实直线上 $\mu_k=(1-1/k)\delta_0+(1/k)\delta_k$ 弱收敛到 $\delta_0$，但因目标边缘恒为零，绝对距离成本恰为一，故 Wasserstein 距离并不趋于零。这与第四十六章的统一矩尾条件一致。

## 76.4 习题

<div data-mb-exercise="ch76-ex01">

证明紧度量空间上的运输成本能达到下确界；写出弱极限保持边缘与成本的论证（使用概率测度在紧空间上的弱序列紧性）。

</div>

<div data-mb-exercise="ch76-ex02">

给定共同的有限 $\delta$-网分割，证明离散化误差不超过 $2\delta$，尤其核查把运输矩阵提升为原空间耦合时零单元质量的情况。

</div>

<div data-mb-exercise="ch76-ex03">

利用有限最优势的距离函数延拓证明紧度量空间的 Lipschitz 对偶，并证明其最大值存在。

</div>

<div data-mb-exercise="ch76-ex04">

使用最优耦合与 Lipschitz 对偶证明 $W_1$ 的所有距离公理；对任意两点 $x,y\in M$ 验证 $W_1(\delta_x,\delta_y)=d(x,y)$。

</div>

<div data-mb-exercise="ch76-ex05">

证明紧空间上的弱收敛和 $W_1$ 收敛等价，说明一致紧的势函数族在反向证明中的作用。另计算非紧实轴上 $\mu_k=(1-1/k)\delta_0+(1/k)\delta_k$ 的弱极限和到该极限的 $W_1$ 距离。

</div>

[本章习题解答](SOLUTIONS.md#第七十六章)
