# 第十六章　扩散一段时间以后，为什么可以用更严格的范数来读

平稳游走对同一个 $L^p$ 范数总是不增，这是取概率平均最直接的后果。更强的问题是：用 $L^2$ 衡量初始尖峰，热流走一段以后，能否改用更重罚尖峰的 $L^4$ 来读，读数仍不增？答案取决于上一章的对数 Sobolev 常数；在许多独立坐标的乘积上，这个常数又恰好只由最慢的坐标决定。

## 16.1　固定时间看范数不够，要让指数跟着变

沿用[上一章](15_finite_graph_entropy_dissipation_and_log_sobolev.md)的有限可逆连续时间生成元 $L$、$\pi$、Dirichlet 形式 $\mathcal E$ 和常数 $\alpha$。记 $\|h\|_p=(\pi |h|^p)^{1/p}$。固定 $p\ge1$ 时，Jensen 与 $\pi P_t=\pi$ 给 $\|P_t h\|_p\le\|h\|_p$；若目标指数变大，光用此式没有答案。

**定理 16.1（Gross 超收缩与对数 Sobolev 的等价）。** 对 $\alpha_0>0$，以下两条等价：

1. 对所有实值 $g$，$\mathcal E(g,g)\ge\alpha_0\operatorname{Ent}_\pi(g^2)$。
2. 对每个 $p_0>1$、$t\ge0$、实值 $f$，有
   $$
   \|P_t f\|_{p(t)}\le\|f\|_{p_0},\qquad
   p(t)=1+(p_0-1)e^{4\alpha_0 t}.
   \tag{16.1}
   $$

**证明。** 先令 $f>0$、$u(t)=P_t f$。设 $p=p(t)$，对 $p^{-1}\log(\pi u^p)$ 求导并用 $\dot u=Lu$，得
$$
\frac{d}{dt}\log\|u\|_p
=\frac{p'}{p^2}\,\frac{\operatorname{Ent}_\pi(u^p)}{\pi u^p}
-\frac{\mathcal E(u^{p-1},u)}{\pi u^p}.
\tag{16.2}
$$
第一项来自指数变化，恰好是熵；第二项来自热流。对 $0<a<b$、$p>1$，由积分与 Cauchy–Schwarz，
$$
(b^{p-1}-a^{p-1})(b-a)
=(p-1)\left(\int_a^b s^{p-2}ds\right)(b-a)
\ge\frac{4(p-1)}{p^2}(b^{p/2}-a^{p/2})^2 .
\tag{16.3}
$$
这里右端来自 $\bigl(\int_a^b s^{p/2-1}ds\bigr)^2$；取极限也适用于 $a=0$。在每条边上用 (16.3)，再以 $g=u^{p/2}$ 用第一条不等式，得到
$$
\mathcal E(u^{p-1},u)\ge\frac{4(p-1)}{p^2}\mathcal E(u^{p/2},u^{p/2})
\ge\frac{4\alpha_0(p-1)}{p^2}\operatorname{Ent}_\pi(u^p).
$$
按 (16.1) 选 $p'=4\alpha_0(p-1)$ 后，(16.2) 非正，积分得结论。非负 $f$ 可加正小常数再取极限；一般实值由 $|P_tf|\le P_t|f|$ 处理。

反向只需 (16.1) 在 $p_0=2$、$f>0$、$t$ 从零增加的情形。在 $t=0$ 两侧相等，所以左侧对数的右导数非正。代入 (16.2) 中 $p=2,p'=4\alpha_0$，得 $\alpha_0\operatorname{Ent}_\pi(f^2)\le \mathcal E(f,f)$。连续性与 $g\mapsto|g|$ 再把它推广到所有实值 $g$。这里的因子 $4$ 随 $\alpha$ 的定义而来；经典方法可参看 [Gross 的对数 Sobolev 论文](https://doi.org/10.2307/2373688)。

## 16.2　先在一个坐标平均，剩余熵不会凭空增加

**引理 16.2（乘积熵的张量化上界）。** 对有限概率 $\pi,\mu$ 及非负 $h(x,y)$，
$$
\operatorname{Ent}_{\pi\otimes\mu}(h)
\le \sum_x\pi_x\operatorname{Ent}_\mu(h(x,\cdot))
+\sum_y\mu_y\operatorname{Ent}_\pi(h(\cdot,y)).
\tag{16.4}
$$

**证明。** 令 $m(x)=\sum_y\mu_y h(x,y)$。把定义中的 $m(x)\log m(x)$ 加上再减掉，直接得到
$$
\operatorname{Ent}_{\pi\otimes\mu}(h)
=\sum_x\pi_x\operatorname{Ent}_\mu(h(x,\cdot))
+\operatorname{Ent}_\pi(m).
$$
要界后项，注意 $\operatorname{Ent}_\pi$ 作为正向量的函数是凸的。沿任意方向 $z$ 的二阶导数为
$$
\sum_x\frac{\pi_x z_x^2}{m_x}
-\frac{(\sum_x\pi_x z_x)^2}{\sum_x\pi_x m_x}\ge0
$$
（把第二个分子的和写成带权内积，再用 Cauchy–Schwarz）。由连续性可延至非负向量。对 $m=\sum_y\mu_y h(\cdot,y)$ 用凸性，即得 (16.4)。原恒等式只需一项条件熵加边际熵；把边际熵换成条件熵平均是上界，并不是双向等式。

## 16.3　乘积里最慢的一个坐标决定锐常数

设两台有限可逆游走各有生成元 $L_1,L_2$、平稳概率 $\pi,\mu$。乘积游走每次只动一个坐标，生成元为
$$
(L_\times g)(x,y)=L_1(g(\cdot,y))(x)+L_2(g(x,\cdot))(y).
$$
它关于 $\pi\otimes\mu$ 可逆，Dirichlet 能量是两份切片能量的平均之和：
$$
\mathcal E_\times(g,g)=
\sum_y\mu_y\mathcal E_1(g(\cdot,y),g(\cdot,y))+
\sum_x\pi_x\mathcal E_2(g(x,\cdot),g(x,\cdot)).
$$

**定理 16.3（张量化不损失维数因子）。** 若两坐标的最佳对数 Sobolev 常数为 $\alpha_1,\alpha_2$，按上述生成元之和计时，乘积的最佳常数为 $\min(\alpha_1,\alpha_2)$；有限多个独立坐标同理。

**证明。** 在 (16.4) 取 $h=g^2$，分别用两个坐标的不等式，得到
$$
\operatorname{Ent}_{\pi\otimes\mu}(g^2)
\le\frac{\sum_y\mu_y\mathcal E_1(g(\cdot,y),g(\cdot,y))}{\alpha_1}
+\frac{\sum_x\pi_x\mathcal E_2(g(x,\cdot),g(x,\cdot))}{\alpha_2}
\le\frac{\mathcal E_\times(g,g)}{\min(\alpha_1,\alpha_2)}.
$$
反过来，取只依赖第一个坐标的非负 $g$，所得比值恰为第一个坐标的比值，对它们取下确界，乘积常数不超过 $\alpha_1$；同理不超过 $\alpha_2$。迭代便得多个坐标的结论。

例如，在 $\{-1,1\}^d$ 上每个坐标以相同速率 $r$ 独立翻转。由上一章的两点常数和定理 16.3，$\alpha_\times=r$ 对任何 $d$ 成立。因此 $\|P_t f\|_4\le\|f\|_2$ 在 $t\ge(\log 3)/(4r)$ 成立。这里固定的是每坐标速率；若模型改成总翻转速率为 $1$ 并均匀选维，实际每坐标 $r=1/d$，通过同一范数门槛的时间就乘上 $d$。维数因子来自模型钟走得更慢，不是乘积证明损失。

## 习题

<div data-mb-exercise="ch16-ex01">

**习题 16.1。** 对固定 $p>1$，证明 (16.3) 的常数 $4(p-1)/p^2$ 不能统一增大。在哪个指数下任意 $a<b$ 都取等？

</div>

<div data-mb-exercise="ch16-ex02">

**习题 16.2。** 设 $h(x,y)=a(x)b(y)\ge0$。直接计算乘积熵，验证 (16.4) 取等，并说明这不意味着一般 $h$ 也取等。

</div>

<div data-mb-exercise="ch16-ex03">

**习题 16.3。** 在 $d$ 维两点乘积上，第 $i$ 个坐标的翻转率为 $r_i>0$。求 $\alpha_\times$、$\lambda_\times$、$\rho_\times$，并说明当一个坐标变慢时，其他坐标是否能补偿它。

</div>

<div data-mb-exercise="ch16-ex04">

**习题 16.4。** 在各比特速率为 $r$ 的乘积图上，若 $\|P_tf\|_q\le\|f\|_p$ 对所有 $f$ 成立（$p,q>1$），从 $f=1+\varepsilon x_1$ 的小偏差读出 $q-1\le(p-1)e^{4rt}$。这说明 (16.1) 的哪点是锐的？

</div>

<div data-mb-exercise="ch16-ex05">

**习题 16.5。** 在均匀 $d$ 维两点乘积上，取 $f=2^{d/2}\mathbf1_{\{(1,\ldots,1)\}}$。求 $\|f\|_2$，并在 $t=(\log3)/(4r)$ 精确计算 $\|P_tf\|_4^4$。比较它与常函数、与上一题的小偏差。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
