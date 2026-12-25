# 第三十九章　维数和列数同时增长，最大相关在哪里发生相变

几十个正态样本的相关表格和成千上万列的相关矩阵，往往不能使用同一个直觉来判断异常值。上一章已把最大相关转化为每一对方向的精确球面尾概率；本章进一步将这个概率展开。当维数远大于列数的对数，所有内积都趋近于零，但其最大值比一个普通内积更大。当列数随维数指数增长，最大相关则可能趋向一个严格正的常数；再增加列数，它甚至会接近一。我们将用同一条尾积分估计证明这三种结果，并保留极限分布中的对数中心修正项，而不是仅给最大值的数量级。

## 39.1 一条可统一使用的球面尾估计

沿用第38章中的独立实球面方向、$q_m(u)$ 和 $M_p$。此处 $p\to\infty$ 且 $m=m_p\to\infty$。记 $0<u<1$，
$$
I_m(u)=\int_u^1(1-r^2)^{(m-3)/2}\,dr,\qquad
A_m(u)=\frac{(1-u^2)^{(m-1)/2}}{(m-1)u}.
$$

**引理 39.1（带有相对误差界的尾积分）。** 对 $m\ge2$，
$$
\frac{A_m(u)}{1+(1-u^2)/[(m-1)u^2]}\le I_m(u)\le A_m(u).
$$
特别地，若 $m\to\infty$ 而 $\sqrt m\,u\to\infty$，则
$$
q_m(u)\sim\sqrt{\frac2\pi}\,
\frac{(1-u^2)^{(m-1)/2}}{\sqrt m\,u}.
$$

**证明。** 对 $F(r)=(1-r^2)^{(m-1)/2}$ 有 $F'(r)=-(m-1)r(1-r^2)^{(m-3)/2}$。分部积分（若导数在端点无界，先截在小于一处再取极限）给出
$$
I_m(u)=A_m(u)-\frac1{m-1}\int_u^1\frac{(1-r^2)^{(m-1)/2}}{r^2}\,dr.
$$
第二项非负，不超过 $(1-u^2)I_m(u)/[(m-1)u^2]$；移项即得到上下界。因此在所述增长条件下 $I_m(u)/A_m(u)\to1$。由 Stirling 公式的 Gamma 比值推论 $\Gamma(z+1/2)/\Gamma(z)\sim z^{1/2}$，有 $c_m\sim\sqrt{m/(2\pi)}$。结合 $q_m=2c_m I_m$ 得结论。证毕。

接下来统一使用一个变量
$$
Y_p=-(m-1)\log(1-M_p^2).
$$
当候选阈值 $y>0$ 时，令
$$
u(y)=\sqrt{1-e^{-y/(m-1)}}.
$$
那么 $\{Y_p\le y\}=\{M_p\le u(y)\}$，且一旦 $\sqrt m\,u(y)\to\infty$，引理恰好给出
$$
N_pq_m(u(y))\sim\frac{p^2 e^{-y/2}}{\sqrt{2\pi m}\,u(y)}.
$$
关键在于分母的尺度随列数的增长速度而变化，进而改变中心化项。

## 39.2 次指数增长：趋零的相关与非平凡涨落

**定理 39.2。** 若 $\log p=o(m)$，则
$$
Y_p-4\log p+\log\log p\Rightarrow Z,
\qquad
\mathbb P(Z\le x)=\exp[-(8\pi)^{-1/2}e^{-x/2}]
$$
对所有实数 $x$ 成立。因此 $M_p\to0$（依概率），并有 $mM_p^2/(4\log p)\to1$（依概率）。若进一步 $\log p=o(\sqrt m)$，则也有
$$
mM_p^2-4\log p+\log\log p\Rightarrow Z.
$$

**证明。** 固定 $x\in\mathbb R$，令 $y=4\log p-\log\log p+x$，它最终为正且 $y/(m-1)\to0$。从 $1-e^{-z}\sim z$ 得到 $\sqrt m\,u(y)\sim2\sqrt{\log p}$，满足引理条件。由于 $p^2e^{-y/2}=\sqrt{\log p}\,e^{-x/2}$，上式给出
$$
N_p q_m(u(y))\to\frac{e^{-x/2}}{\sqrt{8\pi}}.
$$
第38章的 Poisson 极限定理给出所需的分布函数。

该收敛也意味着 $Y_p=4\log p-\log\log p+O_{\mathbb P}(1)$，于是 $Y_p/(m-1)\to0$（依概率），且利用 $M_p^2=1-\exp[-Y_p/(m-1)]$，可得 $M_p\to0$ 和一阶等价关系。

更强的增长条件用于在分布极限中将精确变换替换成二次项。在事件 $M_p^2\le1/2$ 上用 $-\log(1-z)=z+O(z^2)$，有
$$
Y_p-mM_p^2=O_{\mathbb P}(mM_p^4+M_p^2)
=O_{\mathbb P}\left(\frac{(\log p)^2}{m}+\frac{\log p}{m}\right).
$$
该事件概率趋一；右端在加强的假设下趋零。Slutsky 定理完成证明。

即使只需最大相关的一阶近似 $\sqrt{4\log p/m}$，也应区分高阶涨落公式的成立范围。一般的 $\log p=o(m)$ 不足以将精确对数变换丢掉，因为乘上维数以后的二次展开余项未必趋零。

## 39.3 指数和超指数增长：非零极限与贴近一的边界

**定理 39.3。** 若 $(\log p)/m\to a$，其中 $0<a<\infty$，置 $u_a=\sqrt{1-e^{-4a}}$。则 $M_p\to u_a$（依概率），且
$$
\lim_{p\to\infty}\mathbb P(Y_p-4\log p+\log m\le x)
=\exp\left[-\frac{e^{-x/2}}{\sqrt{2\pi}\,u_a}\right].
$$
若 $(\log p)/m\to\infty$，同一结论成立，只需在公式中取 $u_a=1$，同时 $M_p\to1$（依概率）。

**证明。** 在这两种情形均取 $y=4\log p-\log m+x$，其中 $x$ 固定。因 $m\to\infty$，有 $\log m/m\to0$，因此 $y/(m-1)$ 在有限正 $a$ 情形趋于 $4a$，在后一种情形趋于无穷。相应的 $u(y)\to u_a>0$，且 $\sqrt m\,u(y)\to\infty$。在统一的球面尾估计中代入 $p^2e^{-y/2}=\sqrt m\,e^{-x/2}$，得到 $N_p q_m(u(y))\to e^{-x/2}/(\sqrt{2\pi}\,u_a)$。由定理38.2便有上述分布收敛。它意味着
$$
Y_p=4\log p-\log m+O_{\mathbb P}(1).
$$
将随机的 $Y_p/(m-1)$ 代回 $M_p^2=1-\exp[-Y_p/(m-1)]$，可得两个依概率极限。证毕。

这些区间的分界是 $\log p$ 与 $m$ 的比值，不是 $p/m$。有许多相似方向和其中存在实质性总体相关是不同的问题：这里所有方向始终独立均匀，仍会出现非零甚至近一的极端内积。固定维数时第38章的 Weibull 标尺则又不同于 $m\to\infty$ 的上述定理。

经典的 Pearson 相关系数相变理论见 [Cai 与 Jiang 的相变论文](https://arxiv.org/abs/1102.2926)。这里采用球面有效维数 $m$ 和统一的精确尾尺度；应用于中心化独立高斯列时应换成 $m=n-1$，不宜将样本数和平移后一维的自由度混淆。我们仅讨论共同零假设下的最大相关，不从其观测值直接推断哪些总体相关边确实存在。

## 习题

<div data-mb-exercise="ch39-ex01">

取 $m=401,u=1/5$，利用引理39.1求 $A_m(u)/I_m(u)-1$ 的上界。为何这也控制以 $2c_m A_m(u)$ 近似精确边际尾概率的相对误差？

</div>

<div data-mb-exercise="ch39-ex02">

若 $p=\lfloor e^{m^{1/3}}\rfloor$，证明二次变换 $mM_p^2-4\log p+\log\log p$ 具有定理39.2中的极限。求 $m^{1/3}M_p$ 的依概率极限。

</div>

<div data-mb-exercise="ch39-ex03">

若 $\log p/m\to1/4$，求最大相关的依概率极限，并给中心化 $Y_p$ 的极限分布函数。

</div>

<div data-mb-exercise="ch39-ex04">

若 $\log p/m\to\infty$，固定 $x$，令 $y=4\log p-\log m+x$，计算 $N_pq_m(u(y))$ 的极限并推出 $\mathbb P(Y_p\le y)$ 的极限。

</div>

<div data-mb-exercise="ch39-ex05">

在 $\log p=o(m)$ 的情形，为渐近越阈概率 $\alpha\in(0,1)$ 解出定理39.2所需的中心化阈值 $x_\alpha$，并把它变回 $M_p$ 的候选阈值。为何不能不加条件地将候选阈值换成由 $mM_p^2$ 得到的阈值？

</div>
