# 第七十章　Gross 半群方法与完整超收缩

第六十二章的二到四范数比较只是超收缩曲线的一点。本章从第六十三章的对数 Sobolev 不等式推导整条最优曲线，解释为什么指数之差必须按半群时间的指数律变化。仍在均匀布尔立方体 $\Omega_n=\{-1,1\}^n$ 上工作，假定 $n\ge1$。

## 70.1 噪声半群与能量

记 $x^i$ 为翻转第 $i$ 个坐标的点，$D_if(x)=(f(x)-f(x^i))/2$。对实函数定义

$$
L=\sum_{i=1}^n D_i,\qquad
\mathcal E(f,g)=\mathbb E\sum_{i=1}^n D_if\,D_ig.
$$

每个 $D_i$ 是自伴投影：翻转保持均匀测度，且翻转两次为恒等，故 $D_i^*=D_i=D_i^2$。因此 $\mathcal E(f,g)=\mathbb E[fLg]$。在 Fourier 基 $\chi_S=\prod_{i\in S}x_i$ 上，$L\chi_S=|S|\chi_S$。定义

$$
P_t=T_{e^{-t}},\qquad
P_t f=\sum_S e^{-t|S|}\widehat f(S)\chi_S,
\quad t\ge0.
$$

于是 $P_tP_s=P_{t+s}$，$\partial_t P_tf=-LP_tf$。另一方面，$T_\rho f(x)=\mathbb E[f(Y)\mid X=x]$，其中各坐标独立，$\mathbb P(Y_i=x_i\mid X=x)=(1+\rho)/2$。故 $P_t$ 保持正性及常数，并满足 $|P_tf|\le P_t|f|$（复值函数也适用）。

这里与连续空间链式法则不同，$D_i$ 是差分而非导数。必须先建立幂函数的有限差分不等式。

## 70.2 幂函数能量不等式

任取 $q>1$ 及 $a\ge b>0$。由 Cauchy–Schwarz，

$$
\begin{aligned}
(a^{q/2}-b^{q/2})^2
&=\frac{q^2}{4}\left(\int_b^a s^{q/2-1}\,ds\right)^2\\
&\le\frac{q^2}{4}(a-b)\int_b^a s^{q-2}\,ds\\
&=\frac{q^2}{4(q-1)}(a-b)(a^{q-1}-b^{q-1}).
\end{aligned}
$$

两边对交换 $a,b$ 不变，并可连续延伸至 $a,b\ge0$。对非负 $u$，把 $a,b$ 换成 $u(x),u(x^i)$，除以四再取期望并求和，得

$$
\mathcal E(u^{q/2},u^{q/2})
\le\frac{q^2}{4(q-1)}\mathcal E(u^{q-1},u).
$$

利用第六十三章已证的 $\operatorname{Ent}(v^2)\le2\mathcal E(v,v)$，其中 $\operatorname{Ent}(w)=\mathbb E[w\log w]-\mathbb Ew\log\mathbb Ew$（$0\log0=0$），推出

$$
\operatorname{Ent}(u^q)
\le\frac{q^2}{2(q-1)}\mathcal E(u^{q-1},u).
$$

右侧非负，因为幂 $s^{q-1}$ 随 $s\ge0$ 单调增加。

## 70.3 随时间改变的范数

先设 $f>0$，固定 $p>1$，取

$$
u(t)=P_tf,\qquad q(t)=1+(p-1)e^{2t},
\qquad M(t)=\mathbb E u(t)^{q(t)}.
$$

由于空间有限且 $u$ 保持严格正性，所有相关函数可微。记 $q=q(t)$，则

$$
M'=q'\mathbb E[u^q\log u]-q\mathcal E(u^{q-1},u).
$$

由 $\log\|u\|_q=q^{-1}\log M$，

$$
\frac d{dt}\log\|u\|_q
=\frac{q'}{q^2M}\operatorname{Ent}(u^q)
-\frac{\mathcal E(u^{q-1},u)}{M}.
$$

恰有 $q'=2(q-1)$，代入 70.2 的估计得导数不大于零。所以

$$
\|P_tf\|_{1+(p-1)e^{2t}}\le\|f\|_p .
$$

对任意实或复函数 $f$，先将上述结论用于 $|f|+\epsilon>0$，再利用噪声算子正性及 $\epsilon\downarrow0$（有限空间上的范数连续性），得到同样不等式。

**定理 70.1（最优超收缩阈值）。** 对 $1<p\le q<\infty$ 和 $0\le\rho\le1$，

$$
\|T_\rho f\|_q\le\|f\|_p\quad\text{对所有 }f
\quad\Longleftrightarrow\quad
\rho\le\sqrt{\frac{p-1}{q-1}}.
$$

**证明（充分性）。** 由本节半群微分及正函数逼近，已对全部实或复函数得到时间相关范数不等式。若 $\rho>0$，取 $t=-\log\rho$，则 $q\le1+(p-1)e^{2t}$；在概率空间上，较小指数的范数不大于较大者，故结论成立。若 $\rho=0$，$T_0f=\mathbb Ef$，由 Hölder 直接成立。

**证明（必要性）。** 因 $n\ge1$，可以令 $f_\epsilon=1+\epsilon x_1$，$0<\epsilon<1$。Taylor 展开给出

$$
\begin{aligned}
\|f_\epsilon\|_p
&=\left(\frac{(1+\epsilon)^p+(1-\epsilon)^p}2\right)^{1/p}\\
&=1+\frac{p-1}{2}\epsilon^2+o(\epsilon^2).
\end{aligned}
$$

而 $T_\rho f_\epsilon=1+\rho\epsilon x_1$，其 $q$ 范数展开中的二次系数为 $(q-1)\rho^2/2$。比较后除以 $\epsilon^2$ 并令其趋于零，即得 $(q-1)\rho^2\le p-1$。阈值因此不能提高，即使只对严格正的单坐标函数要求不等式也一样。

当 $p=1<q$ 时，同一局部检验说明只有 $\rho=0$ 才可能成立；而 $p=q=1$ 时所有噪声算子均收缩。这些端点与上式的解释一致，但微分证明使用了 $q(t)>1$。

## 70.4 习题

<div data-mb-exercise="ch70-ex01">

验证 $D_i$ 的投影及自伴性质，并由 Fourier 表达证明半群乘法、微分方程及 $\frac d{dt}\|P_tf\|_2^2=-2\mathcal E(P_tf,P_tf)$（$f$ 为实函数）。

</div>

<div data-mb-exercise="ch70-ex02">

对非负实数 $a,b$ 证明 70.2 的幂差不等式，并解释何时 $a=b$ 或 $q=2$ 导致等号；将其求和化为熵估计。

</div>

<div data-mb-exercise="ch70-ex03">

设 $u=P_tf>0$，$q(t)>1$ 为任意光滑指数。逐项求导得到 $\log\|u\|_{q(t)}$ 的公式，并证明 $q'=2(q-1)$ 时该量不增。

</div>

<div data-mb-exercise="ch70-ex04">

由 70.3 推导包括非正实函数和复函数的完整充分性，特别写出 $p=3/2,q=3$ 的最大允许噪声参数。

</div>

<div data-mb-exercise="ch70-ex05">

对 $p\ge1,q>p$ 使用单坐标微扰证明必要性，并对 $p=1$ 讨论可行端点。

</div>

[本章习题解答](SOLUTIONS.md#第七十章)
