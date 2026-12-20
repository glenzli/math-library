# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 两个变量的分布函数不相同，但独立性足以使用命题 1.2 的乘积公式。代入定义 1.5，得到
$$
F_{M_2}(t)=
\begin{cases}
0,&t<0,\\
(1-e^{-t})(1-e^{-2t}),&t\ge 0.
\end{cases}
$$
取 $t=\log 2$，两个因子分别是 $1/2$ 和 $3/4$。因此 $\Pr(M_2>\log 2)=1-(1/2)(3/4)=5/8$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 令 $Y_n=\lambda M_n-\log n$，题中的概率等于 $\Pr(Y_n\le x_n)$，其中 $x_n=(a-1)\log n+b$。定理 1.8 只能直接用于固定的读数；若 $a=1$，读数固定为 $b$，答案就是 $G(b)$。

若 $a<1$，则 $x_n\to-\infty$。任取 $0<\varepsilon<1$，由定义 1.7 中 $G$ 的左端极限，可以选定 $L$ 使 $G(L)<\varepsilon/2$。当 $n$ 足够大时，$x_n\le L$，且由定理 1.8，$\Pr(Y_n\le L)<\varepsilon$。因此 $\Pr(Y_n\le x_n)<\varepsilon$，极限为零。

若 $a>1$，则 $x_n\to+\infty$。选定 $R$ 使 $G(R)>1-\varepsilon/2$。当 $n$ 足够大时，$x_n\ge R$，且 $\Pr(Y_n\le R)>1-\varepsilon$，所以 $\Pr(Y_n\le x_n)>1-\varepsilon$，极限为一。综上，
$$
\lim_{n\to\infty}\Pr(\lambda M_n\le a\log n+b)=
\begin{cases}
0,&a<1,\\
\exp(-e^{-b}),&a=1,\\
1,&a>1.
\end{cases}
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由命题 1.2 和定义 1.5，$F_{M_n}$ 在负半轴为零，在 $[0,\infty)$ 上连续、严格递增，从零趋向一。因此对 $0<p<1$，有唯一的正数 $q_{n,p}$ 满足题意。解 $(1-e^{-\lambda q_{n,p}})^n=p$ 得
$$
q_{n,p}=-\frac1\lambda\log(1-p^{1/n}).
$$
令 $c=-\log p>0$，$h=c/n$。由于 $p^{1/n}=e^{-h}$，且 $x_p=-\log c$，所求偏差可写成
$$
\lambda q_{n,p}-\log n-x_p
=-\log\left(\frac{1-e^{-h}}{h}\right).
$$
用命题 1.11 证明中的积分估计。因为在 $0<s<h$ 上有 $e^{-h}<e^{-s}<1$，所以不等式可取严格形式：
$$
e^{-h}<\frac{1-e^{-h}}{h}<1.
$$
取负对数，得到偏差严格介于 $0$ 与 $h=c/n$ 之间。因此 $\lambda q_{n,p}-\log n\to x_p$。由定义 1.7，$G(x_p)=p$，所以这个极限也是标准 Gumbel 分布的 $p$ 分位数。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 记 $u_+=\max\{u,0\}$。由命题 1.14，对每个 $x\ge 0$，尾概率 $\Pr(D_n>x)$ 等于 $((1-x/n)_+)^n$。事件 $\{a<D_n\le b\}$ 是从 $\{D_n>a\}$ 中去掉 $\{D_n>b\}$，所以
$$
\Pr(a<D_n\le b)=((1-a/n)_+)^n-((1-b/n)_+)^n.
$$
此式在 $a$ 或 $b$ 超过 $n$ 时也成立。对固定的 $a,b$，由命题 1.14 的极限，两项之差趋于 $e^{-a}-e^{-b}$。

由题给的尾积分公式，
$$
\mathbb E[D_n]=\int_0^n(1-x/n)^n\,dx
=n\int_0^1 u^n\,du=\frac{n}{n+1}.
$$
按定义 1.5，参数为 $1$ 的指数分布在 $x\ge 0$ 处的尾概率是 $e^{-x}$，故其均值为 $\int_0^\infty e^{-x}\,dx=1$。这与直接算出的 $\mathbb E[D_n]$ 的极限一致。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 对 $0\le s\le 1$，事件 $\{X_i>1-s\}$ 等于 $\{U_i<s^2\}$。依定义 1.13 和定义 1.1 后的连续性论证，这个事件的概率为 $s^2$，包括 $s=0$ 和 $s=1$。因此 $X_i$ 的分布函数在 $[0,1]$ 上为 $1-(1-t)^2$，区间外分别为 $0$ 和 $1$，在全实轴上连续。各 $X_i$ 仍相互独立，因为涉及各 $X_i$ 的事件可分别写成涉及对应 $U_i$ 的事件。

令 $W_n=\sqrt n(1-M_n)$。对 $0\le x\le\sqrt n$，由命题 1.2 及 $M_n$ 的分布函数连续，
$$
\Pr(W_n>x)=\Pr(M_n<1-x/\sqrt n)
=\left(1-\frac{x^2}{n}\right)^n.
$$
固定 $x\ge 0$，最终有 $n>x^2$，由引理 1.6，右边趋于 $e^{-x^2}$。而 $x<0$ 时，$\Pr(W_n\le x)=0$。因此分布函数的极限为
$$
\lim_{n\to\infty}\Pr(W_n\le x)=
\begin{cases}
0,&x<0,\\
1-e^{-x^2},&x\ge 0.
\end{cases}
$$

若使用倍率 $n$，固定 $x\ge 0$，取 $n>x$。事件 $\{n(1-M_n)\le x\}$ 意味着至少一个 $X_i$ 达到或超过 $1-x/n$。由于单个变量的分布函数连续，每个这样的事件的概率为 $(x/n)^2$。用并集的概率不超过各项概率之和，得到
$$
0\le\Pr(n(1-M_n)\le x)\le n(x/n)^2=\frac{x^2}{n}\longrightarrow 0.
$$
所以乘 $n$ 放得太大：对任何固定的非负读数，放大后的间距落在该读数以内的概率都趋于零。

</div>
