# 第七十七章　Polish 空间上的 Wasserstein 距离与 Kantorovich–Rubinstein 对偶

紧度量空间上的 Wasserstein 对偶可通过有限网点的一致逼近得到。对于不必紧的 Polish 空间，若两边缘具有有限一阶绝对矩，则可控制离散化的积分误差，而无须控制整个空间上的一致误差。本章结合这一近似与概率测度的紧性定理、有限度量空间的单势对偶，证明一般情形的原问题与对偶问题均具有最优解。

## 77.1 一阶绝对矩与最优耦合的存在性

设 $(M,d)$ 为非空完备可分度量空间（特别地是 Polish 空间，此处给定的度量本身完备），固定 $o\in M$，记 $r(x)=d(o,x)$。定义

$$
\mathcal P_1(M)=\left\{\mu:\mu\text{ 为 Borel 概率测度},\
\int r(x)d\mu(x)<\infty\right\}.
$$

选取另一固定基点 $o'$ 不改变该概率测度类，因为 $|d(o,x)-d(o',x)|\le d(o,o')$。对 $\mu,\nu\in\mathcal P_1(M)$，定义

$$
W_1(\mu,\nu)=\inf_{\pi\in\Pi(\mu,\nu)}
\int d(x,y)d\pi(x,y),
$$

其中耦合的定义与第76章相同。由于 $d(x,y)\le r(x)+r(y)$，每个耦合均有有限成本，且乘积测度提供一个可行耦合。

任取趋向下确界的耦合序列 $\pi_k$。Polish 空间上的两个固定边缘概率测度均为紧测度：给定 $\epsilon>0$，有紧集 $K_1,K_2$ 使 $\mu(K_1)>1-\epsilon/2$、$\nu(K_2)>1-\epsilon/2$。于是所有耦合均满足 $\pi_k(K_1\times K_2)>1-\epsilon$，所以耦合列一致紧。乘积空间仍是 Polish 空间，由 Prokhorov 定理可取弱收敛子列 $\pi_{k_j}\Rightarrow\pi$。由投影的连续性，极限保持原边缘分布，故 $\pi$ 仍为耦合。

成本现在可能无界，但对任意 $R>0$，函数 $d(x,y)\wedge R$ 连续有界，故

$$
\int(d\wedge R)d\pi=\lim_j\int(d\wedge R)d\pi_{k_j}
\le\liminf_j\int d\,d\pi_{k_j}.
$$

令 $R\uparrow\infty$，由单调收敛得 $\int d\,d\pi\le W_1(\mu,\nu)$。因为极限测度属于可行耦合集合，反向不等式来自定义，故下确界达到。这一证明不需要整个空间紧或成本有界，使用的是固定边缘的紧性及截断成本的弱连续性。

## 77.2 积分意义下的有限值量化

给定 $\epsilon>0$，先找一个紧集 $K$，使

$$
\int_{M\setminus K}r\,d\mu+\int_{M\setminus K}r\,d\nu<\epsilon.
$$

这是因为 $r\,d\mu,r\,d\nu$ 为有限 Borel 测度，而 Polish 空间上的有限 Borel 测度紧。也可先控制距离函数的尾部积分，再用普通概率测度的紧性控制有界距离区域中紧集补集上的概率质量。必要时将基点 $o$ 加入 $K$。

取 $K$ 的有限 $\epsilon$-网 $\{z_1,\ldots,z_N\}\subset K$，并将 $o$ 也作为网点（重复网点只保留一个）。定义 Borel 映射 $P:M\to\{z_i\}$：将 $K$ 中各点映到编号最小的与其距离不超过 $\epsilon$ 的网点，将 $K$ 外各点映到 $o$。定义两边缘的积分量化误差为

$$
e_\mu=\int d(x,Px)d\mu,\qquad e_\nu=\int d(y,Py)d\nu.
$$

在 $K$ 内逐点距离误差不超过 $\epsilon$，在补集上等于 $r$，故 $e_\mu+e_\nu<3\epsilon$。令 $\mu_P=P_\#\mu,\nu_P=P_\#\nu$。

与第76章相同，取原耦合在 $(P,P)$ 下的推前测度，则由三角不等式得

$$
\int d(Px,Py)d\pi\le\int d(x,y)d\pi+e_\mu+e_\nu.
$$

反向则将离散最优耦合矩阵构造为原空间上的耦合：令 $A_i=P^{-1}(\{z_i\})$（Borel 集），对正质量单元使用各自归一化限制 $\mu_i,\nu_j$，并设 $\pi=\sum_{\gamma_{ij}>0}\gamma_{ij}\mu_i\otimes\nu_j$。由行、列和约束知该耦合具有规定的边缘；对各点对应用 $d(x,y)\le d(Px,Py)+d(x,Px)+d(y,Py)$，积分后两个误差由边缘决定。合并两个方向的估计得

$$
\boxed{|W_1(\mu,\nu)-W_1(\mu_P,\nu_P)|\le e_\mu+e_\nu.}
$$

故积分量化误差的控制足以给出运输成本的逼近，无须整个空间上的逐点一致误差估计。

## 77.3 Kantorovich–Rubinstein 对偶与最优势

定义归一化势函数族

$$
\mathcal L_o=\{f:M\to\mathbb R:\ |f(x)-f(y)|\le d(x,y),\ f(o)=0\}.
$$

其中每个函数都满足 $|f(x)|\le r(x)$，故对两边缘可积。定义对偶值 $D=\sup_{f\in\mathcal L_o}\int f\,d(\mu-\nu)$。类似于紧空间情形，任意可行势的积分差不超过任意耦合的运输成本，故 $D\le W_1$。

对 77.2 的共同有限值量化，由第75章选取离散问题的最优势 $f_P$，归一化 $f_P(o)=0$，并用有限最小值公式延拓：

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

量化误差可任意小，因此

$$
\boxed{W_1(\mu,\nu)=
\sup_{\operatorname{Lip}(f)\le1,\ f(o)=0}\int f\,d(\mu-\nu).}
$$

对偶上确界也可达到。取目标函数值趋于上确界的势序列 $(f_j)\subset\mathcal L_o$，选一个包含 $o$ 的可数稠密集 $\{v_k\}$（有限空间时取有限集）。每个 $(f_j(v_k))_j$ 的绝对值均不超过 $r(v_k)$。通过对角抽取子列，使这些值同时收敛，极限值在稠密集上仍满足 Lipschitz 约束，且由于所有归一化势在 $o$ 处为零，极限亦在该点为零，故唯一连续延拓为 $M$ 上的 $1$-Lipschitz 函数 $f$。事实上子列在每个 $x\in M$ 都趋于 $f(x)$：取 $v_k$ 使其与 $x$ 充分接近，子列函数值与极限函数值之差的绝对值不超过 $2d(x,v_k)+|f_j(v_k)-f(v_k)|$。又 $|f_j(x)|\le r(x)$，由一阶矩假设，对两个固定边缘分别应用支配收敛定理，势函数的积分差收敛至 $f$ 的相应积分差，故最优势存在。

## 77.4 Wasserstein 距离的度量性质

和第76章相同，非负性来自成本；当最优成本为零时，最优耦合集中于 $d=0$ 即 $x=y$ 的集合，故两边缘相等；转置耦合给对称性。三角不等式则由对偶式：对 $\mu,\nu,\lambda\in\mathcal P_1(M)$，同一 $f\in\mathcal L_o$ 的积分差 $\int f\,d(\mu-\lambda)$ 至多 $W_1(\mu,\nu)+W_1(\nu,\lambda)$。对全体势取上确界即可。故 $W_1$ 是 $\mathcal P_1(M)$ 上的有限值度量。势函数的归一化不依赖具体基点，因为不同规范化之间仅差一个常数，常数项的两个边缘积分相消。

## 77.5 习题

<div data-mb-exercise="ch77-ex01">

证明 $\mathcal P_1(M)$ 的定义不依赖基点，且任意两份一阶可积概率测度的运输成本有限。利用一致紧性和有界截断证明最优耦合存在。

</div>

<div data-mb-exercise="ch77-ex02">

构造有限网点映射 $P$，证明两个积分量化误差可任意小。说明如何处理质量为零的量化单元，使构造的原空间耦合仍有规定边缘。

</div>

<div data-mb-exercise="ch77-ex03">

证明两边缘量化后的 $W_1$ 成本误差至多 $e_\mu+e_\nu$，利用离散最优势的 Lipschitz 延拓推出非紧空间的单势对偶。

</div>

<div data-mb-exercise="ch77-ex04">

使用可数稠密集和一阶矩证明最优归一化势存在；解释为什么不需要整个空间上的一致收敛。

</div>

<div data-mb-exercise="ch77-ex05">

证明 $W_1$ 是 $\mathcal P_1(M)$ 上的距离，且对于任意 $\mu\in\mathcal P_1(M)$ 和点 $y\in M$，有 $W_1(\mu,\delta_y)=\int d(x,y)d\mu(x)$。给出相应的最优归一化势。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
