# 第一百二十七章 小集合的 Faber–Krahn 谱轮廓、截断与超 Poincaré 判据

前几章从超 Poincaré 及熵不等式推导热半群平滑界。此处改用局部支撑看同一个问题：一个函数如果只集中在极小的测度集合上，维持这样的集中需要多大的能量？这通过 Faber–Krahn 型谱轮廓刻画，并可由简单的截断论证回到全局函数不等式。局部谱轮廓并不直接等于全空间谱隙，截断高值区和对其能量作估计才是两者之间的桥梁。

## 127.1 测度尺度与 Dirichlet 能量

设 $(X,\mu)$ 为概率空间，$A$ 为非负自伴算子，其保常数对称 Markov 半群记为 $P_t=e^{-tA}$，对应闭形式 $\mathcal E(f)=\|A^{1/2}f\|_2^2$。本章使用实函数，并明确假设形式满足正规截断性质：若 $f$ 属于形式域、$T:\mathbb R\to\mathbb R$ 为一 Lipschitz 且 $T(0)=0$，则 $T(f)$ 仍属于形式域并满足 $\mathcal E(T(f))\le\mathcal E(f)$。例如梯度 Dirichlet 形式和后面将研究的跳跃平方差形式均满足此性质。

对于可测集 $B$，定义支撑限制的最低 Rayleigh 商

$$
\lambda(B)=\inf_{\substack{f\in D(A^{1/2}),\ f\ne0\\ f=0\ \text{a.e.于 }X\setminus B}}
\frac{\mathcal E(f)}{\|f\|_2^2}.
$$

如果没有这样的非零函数，取下确界为 $+\infty$。然后定义谱轮廓

$$
\Lambda(s)=\inf_{\mu(B)\le s}\lambda(B),\qquad0<s\le1.
$$

这里支撑的含义只有测度上的零值条件，不一定要求拓扑开集。等价地可以直接对满足 $\mu(f\ne0)\le s$ 的非零形式域函数取下确界。随着 $s$ 增大，测试集合扩大，所以 $\Lambda$ 非增；因常数在全空间上能量零，$\Lambda(1)=0$。

## 127.2 超 Poincaré 蕴涵谱轮廓增长

假设对于 $r>0$ 有

$$
\|f\|_2^2\le r\mathcal E(f)+\beta(r)\|f\|_1^2.
$$

若 $f$ 支撑于 $\mu(B)\le s$，Cauchy–Schwarz 给 $\|f\|_1^2\le s\|f\|_2^2$。代入并移项得

$$
r\mathcal E(f)\ge (1-s\beta(r))\|f\|_2^2,
$$

故只要 $s\beta(r)<1$，

$$
\boxed{\Lambda(s)\ge\frac{1-s\beta(r)}r.}
$$

即使不存在非零小支撑函数，该不等式仍由 $+\infty$ 约定成立。若每个 $r>0$ 都有有限的 $\beta(r)$，则 $\Lambda(s)\to+\infty$ 当 $s\downarrow0$：给定任意 $M>0$，先取 $r=1/(2M)$，再取 $s\le1/(2\beta(r))$，即得 $\Lambda(s)\ge M$。这是把能量不等式变成小集合局部谱代价的一半方向。

## 127.3 用截断反推全局不等式

反向给任意非零 $f$，记 $L=\|f\|_1>0$。固定 $s\in(0,1]$ 且 $\Lambda(s)>0$，设置截断高度 $b=L/s$ 及

$$
g=(|f|-b)_+,\qquad h=\min(|f|,b),\qquad |f|=g+h.
$$

通过 Markov 不等式，$\mu(g\ne0)=\mu(|f|>b)\le L/b=s$。由正规截断性质，$\mathcal E(g)\le\mathcal E(f)$。若 $\Lambda(s)$ 有限，则谱轮廓定义给

$$
\|g\|_2^2\le\frac{\mathcal E(f)}{\Lambda(s)}.
$$

若 $\Lambda(s)=+\infty$，任何非零 $g$ 会有有限 Rayleigh 商并与定义矛盾，所以 $g=0$，上界仍成立，约定 $1/(+\infty)=0$。另一方面，$0\le h\le b$ 且 $h\le|f|$，故

$$
\|h\|_2^2\le bL=L^2/s.
$$

用 $(g+h)^2\le2g^2+2h^2$ 得全局不等式

$$
\boxed{\|f\|_2^2\le \frac{2}{\Lambda(s)}\mathcal E(f)+\frac2s\|f\|_1^2.}
$$

零函数情形也显然成立。特别若 $\Lambda(s)\to+\infty$，对于任意 $r>0$ 选择足够小的 $s$ 使 $\Lambda(s)\ge2/r$，便得到超 Poincaré 且 $\beta(r)\le2/s$。结合上节，正规截断形式中，存在所有正能量参数的超 Poincaré 等价于小集合谱轮廓趋无穷。

## 127.4 多项式增长的定量等价

对 $\alpha>0$，假设 $\beta(r)\le K r^{-\alpha}$ 当 $0<r\le1$，其中 $K\ge1$。取足够小 $s>0$，使 $r=(2Ks)^{1/\alpha}\le1$。由第2节得

$$
\Lambda(s)\ge \tfrac12(2Ks)^{-1/\alpha}.
$$

反向若存在 $c>0,s_0>0$ 使 $\Lambda(s)\ge c s^{-1/\alpha}$ 对 $0<s\le s_0$ 成立，取

$$
s=\min\bigl(s_0,(cr/2)^\alpha\bigr).
$$

则 $\Lambda(s)\ge2/r$，而 $2/s\le 2/s_0+2(2/(cr))^\alpha$。第3节给 $\beta(r)\le C(1+r^{-\alpha})$。所以一个多项式型小集合 Faber–Krahn 下界与相应超 Poincaré 上界互相推出。例如 $\alpha=d/2$ 时，下界为 $s^{-2/d}$，其对应第123章证明的超收缩短时热界 $B(t)\lesssim t^{-d/2}$。这里 $d=2\alpha$ 是有效尺度参数，不必等同于某个先验几何维数。

相同论证可处理非幂型。例如若 $\beta(r)\le e^{C/r}$ 对 $0<r\le r_0$，取 $r=C/\log(1/(2s))$（$s$ 足够小使其不超过 $r_0$），可得 $\Lambda(s)\ge (2C)^{-1}\log(1/(2s))$。反向若 $\Lambda(s)\ge c\log(1/s)$ 对小 $s$，取 $s\le e^{-2/(cr)}$，即得到指数型 $\beta(r)\lesssim e^{2/(cr)}$。下一章的无限 Bernoulli 乘积正会呈现这种对数谱轮廓。

## 127.5 直接由谱轮廓得到热平滑的积分判据

下面给一个直接积分的版本。假设存在 $s_0\in(0,1)$，使 $\Lambda$ 在 $(0,s_0]$ 有限、正值，且

$$
J(s)=\int_0^s\frac{dv}{v\Lambda(v)}<\infty
\qquad(0<s\le s_0).
$$

用非增性可知其被积函数可测。$J$ 连续严格递增、$J(0)=0$。取非零 $f\in L^1\cap L^2$，令 $L=\|f\|_1$，$u(t)=\|P_tf\|_2^2/L^2$。谱定理给 $u'(t)=-2\mathcal E(P_tf)/L^2$ 对 $t>0$ 成立。由 $L^1$ 压缩和第3节，当 $u(t)\ge4/s_0$，取 $s=4/u(t)\le s_0$，则

$$
u(t)\le \frac{2\mathcal E(P_tf)}{L^2\Lambda(4/u(t))}+\frac{u(t)}2,\qquad
-u'(t)\ge\frac{u(t)\Lambda(4/u(t))}2.
$$

如果在正时间 $t$ 仍有 $u(t)>4/s_0$，单调性保证此前也在该范围内。分离变量（或以绝对连续积分原函数作链式变换）得

$$
\frac t2\le
\int_{u(t)}^{u(0)}\frac{dw}{w\Lambda(4/w)}
\le\int_{u(t)}^\infty\frac{dw}{w\Lambda(4/w)}
=J(4/u(t)).
$$

链式分离不要求 $\Lambda$ 光滑：在该区间 $-u'>0$，可作单调可微变量换元；积分中的非增轮廓可用可测函数换元公式。零时间端可先从正时间 $\varepsilon$ 积起，再令 $\varepsilon\downarrow0$。对 $0<t<2J(s_0)$，因此

$$
u(t)\le \frac4{J^{-1}(t/2)}.
$$

若已经低于 $4/s_0$，这个上界仍成立。该界不依赖初始 $L^2/L^1$ 比。推广到 $L^1$ 输入再用半群自伴与分解 $P_{2t}=P_tP_t$，得到

$$
\|P_{2t}\|_{1\to\infty}
\le \|P_t\|_{1\to2}^2
\le \frac4{J^{-1}(t/2)} .
$$

更长时间由压缩性质得到有限界。因此这是完整的超收缩充分条件。对幂型轮廓，$J(s)\lesssim s^{1/\alpha}$ 与上一节相符；若 $\Lambda(s)$ 只可比于 $\log(1/s)$，该积分在零点发散，所以这一充分条件失效。不能单凭 $\Lambda(s)$ 趋无穷便断言有热核超收缩。

## 习题

<div data-mb-exercise="ch127-ex01">

由超 Poincaré 和小支撑 Cauchy–Schwarz 证明谱轮廓下界，并推得 $\Lambda(s)\to\infty$。

</div>

<div data-mb-exercise="ch127-ex02">

用截断 $g=(|f|-L/s)_+$ 推导全局不等式，特别处理 $\Lambda(s)=+\infty$ 的情形。

</div>

<div data-mb-exercise="ch127-ex03">

证明多项式型谱轮廓与超 Poincaré 上界互相推出，核对参数 $\alpha=d/2$ 的指数。

</div>

<div data-mb-exercise="ch127-ex04">

证明指数型超 Poincaré 上界和对数谱轮廓下界互相推出（常数允许不同），并说明 $J$ 积分对于恰为对数阶的轮廓为何发散。

</div>

<div data-mb-exercise="ch127-ex05">

推导谱轮廓积分判据的微分不等式和反函数热界；对 $\Lambda(s)=c s^{-1/\alpha}$ 的小尺度模型求相应短时幂次。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十七章)
