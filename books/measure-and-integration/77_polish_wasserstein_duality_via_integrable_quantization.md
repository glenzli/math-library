# 第七十七章　Polish 空间上的 Wasserstein 距离与 Kantorovich–Rubinstein 对偶

第76章通过有限网点逼近证明紧度量空间的 Wasserstein 最优运输与 Lipschitz 对偶。若空间不紧，有限网点通常无法逐点控制整个空间的距离误差，也可能出现无界运输成本。本章说明只要概率测度具有有限一阶矩，就能按积分意义控制离散化误差。结合概率测度的紧性定理和有限对偶，这足以推广原问题、对偶问题及两边的最优解存在性。

## 77.1 一阶矩及最优耦合

设 $(M,d)$ 为非空 Polish 空间（完备可分度量空间），固定 $o\in M$，记 $r(x)=d(o,x)$。定义

$$
\mathcal P_1(M)=\left\{\mu:\mu\text{ 为 Borel 概率测度},\
\int r(x)d\mu(x)<\infty\right\}.
$$

选择其他固定基点 $o'$ 不影响此类，因为 $|d(o,x)-d(o',x)|\le d(o,o')$。对 $\mu,\nu\in\mathcal P_1(M)$，定义

$$
W_1(\mu,\nu)=\inf_{\pi\in\Pi(\mu,\nu)}
\int d(x,y)d\pi(x,y),
$$

其中耦合的定义与第76章相同。由于 $d(x,y)\le r(x)+r(y)$，每个耦合均有有限成本，特别独立耦合存在。

任取趋向下确界的耦合序列 $\pi_k$。两个固定概率边缘在 Polish 空间上都是紧的：给定 $\epsilon>0$，有紧集 $K_1,K_2$ 使 $\mu(K_1)>1-\epsilon/2$、$\nu(K_2)>1-\epsilon/2$。于是所有耦合均满足 $\pi_k(K_1\times K_2)>1-\epsilon$，所以耦合列一致紧。乘积空间仍是 Polish 空间，由 Prokhorov 定理可取弱收敛子列 $\pi_{k_j}\Rightarrow\pi$。边缘通过连续投影保持，故 $\pi$ 仍为耦合。

成本现在可能无界，但对任意 $R>0$，函数 $d(x,y)\wedge R$ 连续有界，故

$$
\int(d\wedge R)d\pi=\lim_j\int(d\wedge R)d\pi_{k_j}
\le\liminf_j\int d\,d\pi_{k_j}.
$$

令 $R\uparrow\infty$，由单调收敛得 $\int d\,d\pi\le W_1(\mu,\nu)$。因为它本身是可行耦合，反向不等式来自定义，故下确界达到。这一证明不需要整个空间紧或成本有界，只需边缘紧及下截断可通过弱极限。

## 77.2 有限可积离散化

给定 $\epsilon>0$，先找一个紧集 $K$，使

$$
\int_{M\setminus K}r\,d\mu+\int_{M\setminus K}r\,d\nu<\epsilon.
$$

这是因为 $r\,d\mu,r\,d\nu$ 为有限 Borel 测度，而 Polish 空间上的有限 Borel 测度紧。可等价地先截断大距离尾部，再用普通概率测度的紧性控制有界距离区域中未被紧集覆盖的质量。必要时将基点 $o$ 加入 $K$。

取 $K$ 的有限 $\epsilon$-网 $\{z_1,\ldots,z_N\}\subset K$，并将 $o$ 也作为网点。定义 Borel 映射 $P:M\to\{z_i\}$：在 $K$ 内送入第一个距离不超过 $\epsilon$ 的网点，在 $K$ 外送入 $o$。记两个平均量化误差为

$$
e_\mu=\int d(x,Px)d\mu,\qquad e_\nu=\int d(y,Py)d\nu.
$$

在 $K$ 内单点误差最多 $\epsilon$，在外面恰为 $r$，故 $e_\mu+e_\nu<3\epsilon$。令 $\mu_P=P_\#\mu,\nu_P=P_\#\nu$。

与第76章相同，对原耦合使用 $(P,P)_\#$，则三角不等式给

$$
\int d(Px,Py)d\pi\le\int d(x,y)d\pi+e_\mu+e_\nu.
$$

反向则把离散最优耦合矩阵提升：令 $A_i=P^{-1}(\{z_i\})$（Borel 集），对正质量单元使用各自归一化限制 $\mu_i,\nu_j$，并设 $\pi=\sum_{\gamma_{ij}>0}\gamma_{ij}\mu_i\otimes\nu_j$。仍由行列和证明是原边缘耦合；对点对使用 $d(x,y)\le d(Px,Py)+d(x,Px)+d(y,Py)$，积分后两个误差由边缘决定。两侧合起来得

$$
\boxed{|W_1(\mu,\nu)-W_1(\mu_P,\nu_P)|\le e_\mu+e_\nu.}
$$

因此控制的是平均误差，不必在整个非紧空间上要求逐点一致的量化精度。

## 77.3 单势 Lipschitz 对偶及最优势

定义归一化势函数族

$$
\mathcal L_o=\{f:M\to\mathbb R:\ |f(x)-f(y)|\le d(x,y),\ f(o)=0\}.
$$

其中每个函数都满足 $|f(x)|\le r(x)$，故对两边缘可积。定义对偶值 $D=\sup_{f\in\mathcal L_o}\int f\,d(\mu-\nu)$。和紧空间情形一样，任何势在耦合下的积分差至多运输成本，故 $D\le W_1$。

对 77.2 的共同有限量化，由第75章选取离散最优势 $f_P$，规范化 $f_P(o)=0$，并用有限最小值公式延拓：

$$
F_P(x)=\min_i\{f_P(z_i)+d(x,z_i)\}.
$$

如第76章证明，它属于 $\mathcal L_o$ 且在所有网点取原值。由 $|F_P(x)-F_P(Px)|\le d(x,Px)$，

$$
\begin{aligned}
D&\ge\int F_P\,d(\mu-\nu)\\
&\ge\int f_P\,d(\mu_P-\nu_P)-(e_\mu+e_\nu)\\
&=W_1(\mu_P,\nu_P)-(e_\mu+e_\nu)\\
&\ge W_1(\mu,\nu)-2(e_\mu+e_\nu).
\end{aligned}
$$

量化误差可以任意小，因此

$$
\boxed{W_1(\mu,\nu)=
\sup_{\operatorname{Lip}(f)\le1,\ f(o)=0}\int f\,d(\mu-\nu).}
$$

上确界也能达到。取趋近上确界的势序列 $(f_j)\subset\mathcal L_o$，选一个包含 $o$ 的可数稠密集 $\{v_k\}$（有限空间时取有限集）。每个 $(f_j(v_k))_j$ 都有一致有限界 $r(v_k)$。通过对角抽取子列，使这些值同时收敛，对应极限函数在稠密集上仍满足 Lipschitz 约束，故唯一延拓成 $M$ 上的 $1$-Lipschitz 函数 $f$。事实上子列在每个 $x\in M$ 都趋于 $f(x)$：选 $v_k$ 与 $x$ 任意靠近，子列值与极限值之间的误差最多为 $2d(x,v_k)+|f_j(v_k)-f(v_k)|$。又 $|f_j(x)|\le r(x)$，由一阶矩假设和支配收敛，测试积分差收敛到 $f$ 的差，故最优势存在。

## 77.4 距离的性质

和第76章相同，非负性来自成本；零成本由最优耦合与 $d=0$ 等价于 $x=y$ 得到两边缘相等；转置耦合给对称性。三角不等式则由对偶式：对 $\mu,\nu,\lambda\in\mathcal P_1(M)$，同一 $f\in\mathcal L_o$ 的积分差 $\int f\,d(\mu-\lambda)$ 至多 $W_1(\mu,\nu)+W_1(\nu,\lambda)$。对全体势取上确界即可。于是 $W_1$ 是 $\mathcal P_1(M)$ 上的有限距离。对偶规范化不依赖具体基点，因为不同规范化之间仅差一个常数，常数的边缘积分差为零。

## 77.5 习题

<div data-mb-exercise="ch77-ex01">

证明 $\mathcal P_1(M)$ 的定义不依赖基点，且任意两份一阶可积概率测度的运输成本有限。利用一致紧性和有界截断证明最优耦合存在。

</div>

<div data-mb-exercise="ch77-ex02">

构造有限网点映射 $P$，证明两个平均量化误差可以控制到任意小。核对量化单元为零质量时的提升构造。

</div>

<div data-mb-exercise="ch77-ex03">

证明量化两边缘之后的 $W_1$ 成本误差至多 $e_\mu+e_\nu$，利用有限最优势延拓推出非紧空间的单势对偶。

</div>

<div data-mb-exercise="ch77-ex04">

使用可数稠密集和一阶矩证明最优归一化势存在；解释为什么不需要整个空间上的一致收敛。

</div>

<div data-mb-exercise="ch77-ex05">

证明 $W_1$ 是 $\mathcal P_1(M)$ 上的距离，且对于任意 $\mu\in\mathcal P_1(M)$ 和点 $y\in M$，有 $W_1(\mu,\delta_y)=\int d(x,y)d\mu(x)$。给出相应的最优归一化势。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
