# 第四百四十五章　超收缩与 Bonami–Beckner 噪声算子：为什么随机更新可以将较低阶范数控制提高到较高阶？

一个保持平稳分布的随机更新算子当然不会增大同一种 $L^p$ 范数，这是 Jensen 不等式的直接结果。但对于某些动力学，还存在更有力量的性质：经过一定时间的随机更新后，即使使用指数更高、因而通常更敏感的范数，结果也能由更新之前指数较低的范数控制。这称为超收缩，它能够将函数的少量非零取值与不同 Fourier 层级的质量联系起来。我们将从上一章的对数 Sobolev 不等式出发，证明有限可逆半群的超收缩定理，再特化到超立方体上的噪声算子。这也为下一章的布尔函数影响力分析建立主要工具。

## 445.1 普通收缩和超收缩的区别

设 $P$ 为有限 Markov 核，$\pi$ 为全支撑平稳概率。对于实函数 $f$ 以及 $p\ge1$，定义平稳范数

$$
 \|f\|_{p,\pi}=\left(\sum_x\pi(x)|f(x)|^p\right)^{1/p}.
$$

由 $|Pf(x)|^p\le P(|f|^p)(x)$ 及 $\pi P=\pi$，得 $\|Pf\|_{p,\pi}\le\|f\|_{p,\pi}$。在有限概率空间上，若 $q>p$，则 $\|f\|_{q,\pi}\ge\|f\|_{p,\pi}$；可对 $|f|^p$ 应用幂 $q/p$ 的 Jensen 不等式得到。因而只知道 $P$ 是概率核，不能推出 $\|Pf\|_q\le\|f\|_p$。

下面设 $Q$ 为有限不可约可逆连续时间生成元，平稳概率为 $\pi$，半群 $K_t=e^{tQ}$，Dirichlet 能量

$$
 \mathcal E(f,g)=-\langle f,Qg\rangle_\pi
 =\frac12\sum_{x,y}\pi(x)q_{xy}(f(x)-f(y))(g(x)-g(y)).
$$

假设它满足第 443 章归一化的对数 Sobolev 不等式，常数 $\alpha>0$：

$$
 \operatorname{Ent}_\pi(f^2)\le\frac2\alpha\mathcal E(f,f).
 \tag{445.1}
$$

将证明对于每个 $p>1$ 与 $t\ge0$，可以把输出指数提高为 $q(t)=1+(p-1)e^{2\alpha t}$，仍控制在输入的 $p$ 范数以内。

## 445.2 幂函数的能量比较

**引理（幂差不等式）。** 若 $a,b>0$、$r>1$，则

$$
 (a^{r-1}-b^{r-1})(a-b)
 \ge\frac{4(r-1)}{r^2}(a^{r/2}-b^{r/2})^2.
 \tag{445.2}
$$

**证明。** 不妨 $a\ge b$。利用微积分基本定理，

$$
 a^{r-1}-b^{r-1}=(r-1)\int_b^a s^{r-2}ds,\qquad
 a^{r/2}-b^{r/2}=\frac r2\int_b^a s^{(r-2)/2}ds.
$$

Cauchy–Schwarz 给 $\left(\int_b^a s^{(r-2)/2}ds\right)^2\le(a-b)\int_b^a s^{r-2}ds$，移项得式 (445.2)。交换 $a,b$ 两侧均不变；若端点为零，则从正数连续逼近即可，因为所涉及的幂 $r-1,r/2$ 均正。证毕。

对每条非对角正速率边应用式 (445.2)，给非负函数 $u$ 的能量比较

$$
 \mathcal E(u^{r-1},u)
 \ge\frac{4(r-1)}{r^2}\mathcal E(u^{r/2},u^{r/2}).
 \tag{445.3}
$$

在 $r=2$ 时两侧恰相等。正因子 $r-1$ 是下文决定输出范数指数增长方式的核心。

## 445.3 对时间变化的范数求导

给定严格正函数 $f$，令 $u(t)=K_tf$。概率半群保持正性，故 $u(t)$ 处处正且 $u'(t)=Qu(t)$。设可微指数函数 $r(t)>1$，记

$$
 M(t)=\pi(u(t)^{r(t)}),\qquad
 J(t)=\log\|u(t)\|_{r(t),\pi}=\frac1{r(t)}\log M(t).
$$

在以下求导中简记 $u=u(t),r=r(t)$。逐项求导得

$$
 M'(t)=r'\pi(u^r\log u)+r\pi(u^{r-1}Qu).
$$

于是

$$
 \begin{aligned}
 J'(t)
 &=-\frac{r'}{r^2}\log M
   +\frac{r'\pi(u^r\log u)}{rM}
   +\frac{\pi(u^{r-1}Qu)}{M}\\
 &=\frac{r'}{r^2M}\operatorname{Ent}_\pi(u^r)
   -\frac1M\mathcal E(u^{r-1},u).
 \end{aligned}
 \tag{445.4}
$$

熵项的识别用到
$\operatorname{Ent}_\pi(u^r)=r\pi(u^r\log u)-M\log M$。当 $r'=0$ 时，导数完全来自非负能量耗散，故是普通范数收缩。允许 $r'>0$ 时，第一个熵项会抵消一部分能量耗散，必须用函数不等式保证最终导数仍不正。

## 445.4 从对数 Sobolev 推出超收缩

**定理。** 若式 (445.1) 成立，则对任意 $p>1$ 与 $t\ge0$，

$$
 \boxed{\ \|K_tf\|_{1+(p-1)e^{2\alpha t},\pi}\le\|f\|_{p,\pi}.\ }
 \tag{445.5}
$$

**证明。** 对正函数，将式 (445.1) 应用于 $u^{r/2}$，得 $\operatorname{Ent}_\pi(u^r)\le(2/\alpha)\mathcal E(u^{r/2},u^{r/2})$。令 $r(t)=1+(p-1)e^{2\alpha t}$，则 $r'=2\alpha(r-1)>0$。将式 (445.3) 及这份熵界代入式 (445.4)，

$$
 J'(t)\le
 \frac{1}{r^2M}
 \left(\frac{2r'}{\alpha}-4(r-1)\right)
  \mathcal E(u^{r/2},u^{r/2})=0.
$$

故 $J(t)\le J(0)$，用指数函数恢复范数即得式 (445.5)。对非负函数 $f$，可以先将 $f+\varepsilon$ 代入后令 $\varepsilon\downarrow0$；有限状态上范数连续、半群线性，结论仍成立。最后对任意实函数，概率核给 $|K_tf|\le K_t|f|$，右侧用非负函数版本，得到完全结论。证毕。

对于 $1<p\le q<\infty$，如果 $q-1\le(p-1)e^{2\alpha t}$，由概率空间范数关于指数单调递增，仍有 $\|K_tf\|_q\le\|f\|_p$。该时间阈值来自对数 Sobolev 常数，不需要显式计算转移矩阵的全部特征值。

在有限可逆链上，上述联系还有反向推论。假定式 (445.5) 以某个 $\alpha>0$ 对全部函数和全部 $t\ge0$ 成立；取 $p=2$，严格正函数 $f$，在零时刻的右导数 $J'(0)\le0$。此时 $r=2,r'=2\alpha$，由式 (445.4)，

$$
 0\ge J'(0)=
 \frac{\alpha}{2\pi(f^2)}\operatorname{Ent}_\pi(f^2)
 -\frac{\mathcal E(f,f)}{\pi(f^2)}.
$$

整理便得式 (445.1) 对正函数成立；加小常数取极限扩展到非负函数，再使用取绝对值不增加能量扩展至所有实函数。这说明在采用统一归一化的情况下，对数 Sobolev 不等式和上述超收缩族互相刻画。

## 445.5 超立方体的噪声算子

在 $\Omega=\{-1,1\}^m$ 上取均匀概率。对于参数 $0\le\rho\le1$，定义噪声算子 $T_\rho$：给定输入 $x$，每个坐标独立以概率 $\rho$ 保持 $x_i$，以概率 $1-\rho$ 重新抽取一个均匀符号，得到随机 $Y$，令

$$
 (T_\rho f)(x)=\mathbb E[f(Y)\mid x].
$$

等价描述是，每个坐标以概率 $(1+\rho)/2$ 保持符号，以概率 $(1-\rho)/2$ 反转符号。记 Fourier 字符 $\chi_S(x)=\prod_{i\in S}x_i$。由于 $\mathbb E[Y_i\mid x_i]=\rho x_i$，且条件坐标独立，

$$
 T_\rho\chi_S=\rho^{|S|}\chi_S.
 \tag{445.6}
$$

字符构成正交归一基（第 430.5、437.2 节），所以 $T_\rho T_\sigma=T_{\rho\sigma}$。每个坐标以速率一重采的连续时间乘积链，在时刻 $t$ 单坐标未被更新的概率是 $e^{-t}$，因此该半群恰为 $K_t=T_{e^{-t}}$。上一章已证明每个均匀重采两点链的最佳对数 Sobolev 常数一，速率一乘积链由精确张量化仍具有常数一。

由式 (445.5) 即得 **Bonami–Beckner 超收缩不等式**：

$$
 1<p\le q<\infty,\qquad 0\le\rho\le\sqrt{\frac{p-1}{q-1}}
 \quad\Longrightarrow\quad
 \|T_\rho f\|_q\le\|f\|_p.
 \tag{445.7}
$$

对 $\rho>0$，取 $t=-\log\rho$，输出指数上限为 $1+(p-1)/\rho^2$，正好给所述条件。当 $\rho=0$，$T_0 f$ 为常数均值，结论由 $\left|\mathbb Ef\right|\le\|f\|_p$ 直接成立。

## 445.6 从小支撑控制低阶 Fourier 质量与低次函数的范数

先取 $q=2,p=1+\rho^2$，其中 $0<\rho\le1$。由式 (445.7) 与 Fourier 正交性，

$$
 \sum_{S\subseteq[m]}\rho^{2|S|}\widehat f(S)^2
 =\|T_\rho f\|_2^2\le\|f\|_{1+\rho^2}^2.
 \tag{445.8}
$$

若 $f=\mathbf1_A$ 为指标函数，$A$ 的均匀概率为 $\delta$，则右端为 $\delta^{2/(1+\rho^2)}$。因此对非负整数 $k$，利用 $|S|\le k$ 时权重至少 $\rho^{2k}$，

$$
 \sum_{|S|\le k}\widehat{\mathbf1_A}(S)^2
 \le \rho^{-2k}\delta^{2/(1+\rho^2)}.
 \tag{445.9}
$$

这个结论在 $\delta$ 很小时尤其有用：函数平方范数为 $\delta$，但带有足够噪声后的平方范数可以降到更小量级。下一章会对坐标差分函数应用相同结论来控制低阶影响力。

其次设 $f$ 是 Fourier 次数至多 $k$ 的实函数（只有 $|S|\le k$ 的系数可能非零）。对 $2\le q<\infty$ 取 $\rho=1/\sqrt{q-1}$，定义函数 $g$ 的 Fourier 系数为 $\widehat g(S)=\rho^{-|S|}\widehat f(S)$。于是 $T_\rho g=f$。式 (445.7)（$p=2$）给

$$
 \|f\|_q\le\|g\|_2
 =\left(\sum_{|S|\le k}\rho^{-2|S|}\widehat f(S)^2\right)^{1/2}
 \le(q-1)^{k/2}\|f\|_2.
 \tag{445.10}
$$

这一结论将低次数布尔立方体函数的高阶矩控制在二阶矩上，其常数与环境维数 $m$ 无关，而依赖次数 $k$。它并不意味着所有任意高次数函数都具有同样的范数比较因子。

## 习题

<div data-mb-exercise="ch445-ex01">

对一个具有正对数 Sobolev 常数 $\alpha=1/2$ 的有限可逆半群，若初始范数指数为 $p=2$，希望将输出范数指数提高到 $q=5$，由式 (445.5) 求充分运行时间。

</div>

<div data-mb-exercise="ch445-ex02">

在布尔立方体的噪声算子中，若 $\rho=1/2$，输入指数 $p=3/2$，求式 (445.7) 允许的最大输出指数 $q$。再求若目标输出为 $q=9$、输入为 $p=2$ 时所允许的最大噪声保留参数 $\rho$。

</div>

<div data-mb-exercise="ch445-ex03">

设函数 $f$ 的 Fourier 次数不超过三，且 $\|f\|_2=2$。用式 (445.10) 控制 $\|f\|_4$ 并给四阶矩 $\mathbb E|f|^4$ 的上界。

</div>

<div data-mb-exercise="ch445-ex04">

设布尔立方体中集合 $A$ 的均匀测度为 $1/16$，使用 $\rho=1/\sqrt3$ 和式 (445.8) 给 $\|T_\rho\mathbf1_A\|_2^2$ 上界，再用式 (445.9) 给次数至多一的 Fourier 质量上界。

</div>

<div data-mb-exercise="ch445-ex05">

在 $\{-1,1\}^2$ 上定义 $f(x)=x_1+2x_2+x_1x_2$，求其噪声图像 $T_\rho f$、准确的 $\|T_\rho f\|_2^2$，并验证当 $\rho=1/2$ 时平方范数不超过原始平方范数。

</div>
