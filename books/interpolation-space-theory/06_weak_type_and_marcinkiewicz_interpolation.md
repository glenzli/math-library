# 第六章　两个弱型估计怎样推出一个强范数

有些算子的输出很难直接平方积分，但容易回答「输出超过某个高度的区域有多大」。第五章把这样的高度计数和重排联系起来：一个函数即使在每个高度都满足幂次尾界，也未必在同一个指数下可积。那么，如果同一个算子在两个不同指数上都给得出尾界，能不能在中间恢复通常的 $L^p$ 范数？关键是不能拿其中一条尾界整段积分。对每个输出高度，先把输入拆成大值和小值，再分别使用两个端点。

## 6.1 弱型约束跟强型约束差在哪里

设 $(X,\mu)$、$(Y,\nu)$ 是两个 $\sigma$-有限测度空间。对输出函数 $g$，用 $d_g(t)=\nu\{y:|g(y)|>t\}$ 表示高度分布。给定 $1\le s<\infty$，算子 $T$ 的**弱型 $(s,s)$** 估计是
$$
d_{Tf}(t)\le \left(\frac{A_s\|f\|_{L^s(X)}}{t}\right)^s
\qquad(f\in L^s(X),\ t>0).
\tag{6.1}
$$
对 $s>1$，这等价于第五章的重排量 $R_{s,\infty}(Tf)\le A_s\|f\|_s$；对 $s=1$ 则直接使用（6.1）作为定义。**强型 $(s,s)$** 要求 $\|Tf\|_{L^s(Y)}\le A_s\|f\|_{L^s(X)}$，它由 Chebyshev 不等式推出同常数的弱型。反向推不出来：非负函数 $g(y)=y^{-1/s}$ 于 $(0,1)$ 有 $\sup_{t>0}t\,d_g(t)^{1/s}=1$，但 $\int_0^1g^s=\int_0^1 y^{-1}dy=\infty$。

以下算子取非负可测函数值，允许暂时取 $+\infty$，并满足对任意输入 $f,g$ 和标量 $c$，
$$
T(f+g)\le Tf+Tg,\qquad T(cf)=|c|Tf
\tag{6.2}
$$
几乎处处成立。这样的 $T$ 称为次线性；复线性算子 $S$ 的模 $Tf=|Sf|$ 符合该定义，但（6.2）也包括取绝对值后再求平均的算子。几乎处处意义只需对每次固定拆分成立，以下估计的是高度分布，不要求为所有拆分同时选一个零测集。

## 6.2 随输出高度调整输入截断

**定理 6.1（对角型 Marcinkiewicz 插值）。** 取 $1\le a<p<b<\infty$。设 $T$ 在 $L^a(X)+L^b(X)$ 上次线性，满足弱型 $(a,a)$ 与 $(b,b)$，常数分别为 $A,B>0$。先定义 $\theta\in(0,1)$ 使 $1/p=(1-\theta)/a+\theta/b$，则每个 $f\in L^p(X)$ 都满足
$$
\|Tf\|_{L^p(Y)}
\le 2\left(\frac{p}{p-a}+\frac{p}{b-p}\right)^{1/p}
     A^{1-\theta}B^\theta\|f\|_{L^p(X)}.
\tag{6.3}
$$
这是一个具体上界，不宣称最佳常数。只证明相同输入和输出指数的对角形式。

**证明。** 对 $t,\lambda>0$，拆成
$$
f_{>t}=f\mathbf1_{\{|f|>\lambda t\}},\qquad f_{\le t}=f\mathbf1_{\{|f|\le\lambda t\}}.
$$
因 $a<p$，在大值区有 $|f|^a\le(\lambda t)^{a-p}|f|^p$；因 $p<b$，在小值区有 $|f|^b\le(\lambda t)^{b-p}|f|^p$。因此两个分量分别属于 $L^a,L^b$，特别地 $f$ 在算子定义域。若 $Tf>t$，则 $T f_{>t}>t/2$ 或 $T f_{\le t}>t/2$（忽略固定 $t$ 下的零测集）。由两个端点估计，
$$
d_{Tf}(t)\le (2A)^a t^{-a}\int_{\{|f|>\lambda t\}} |f|^a\,d\mu
          +(2B)^b t^{-b}\int_{\{|f|\le\lambda t\}} |f|^b\,d\mu.
\tag{6.4}
$$
按第五章的层积分公式，$\|Tf\|_p^p=p\int_0^\infty t^{p-1}d_{Tf}(t)\,dt$。两项非负，可用 Tonelli 换序。对任一 $x$ 处的 $r=|f(x)|>0$，第一项只积 $0<t<r/\lambda$，产生
$$
r^a\int_0^{r/\lambda} t^{p-a-1}\,dt
= \frac{\lambda^{a-p}}{p-a}r^p.
$$
第二项只积 $t\ge r/\lambda$，产生
$$
r^b\int_{r/\lambda}^\infty t^{p-b-1}\,dt
= \frac{\lambda^{b-p}}{b-p}r^p.
$$
$r=0$ 的原被积函数始终是零，直接取零。两项的收敛分别来自 $p>a$ 和 $p<b$。这样得到
$$
\|Tf\|_p^p\le p\left[\frac{(2A)^a\lambda^{a-p}}{p-a}
              +\frac{(2B)^b\lambda^{b-p}}{b-p}\right]\|f\|_p^p.
\tag{6.5}
$$
选择 $\lambda$ 使两项的分子相等，即 $\lambda^{b-a}=(2A)^a/(2B)^b$。代入，两项共同的分子为 $(2A)^{a(b-p)/(b-a)}(2B)^{b(p-a)/(b-a)}$，其 $p$ 次根正好是 $2 A^{1-\theta}B^\theta$。这给出（6.3）。端点处分母变成零，反映的是相应层积分真正失去可积性，并非一个可以随手补掉的技术缺口。

## 6.3 当一端只需控制最大值

**命题 6.2（无穷端点）。** 设 $1\le a<p<\infty$，$T$ 在 $L^a+L^\infty$ 上次线性，有弱型 $(a,a)$ 常数 $A>0$ 及 $\|Tf\|_\infty\le B\|f\|_\infty$，$B>0$。则
$$
\|Tf\|_p\le 2\left(\frac{p}{p-a}\right)^{1/p}
 A^{a/p}B^{1-a/p}\|f\|_p.
\tag{6.6}
$$

**证明。** 仍按 $|f|>\lambda t$ 拆分，改取 $\lambda=1/(2B)$。小值分量有 $\|T f_{\le t}\|_\infty\le B\lambda t=t/2$，所以它不会单独触发第二个坏事件。保留（6.4）的第一项并换序，得 $\|Tf\|_p^p\le[p/(p-a)](2A)^a(2B)^{p-a}\|f\|_p^p$。取次方根得（6.6）。这个证明没有把有限 $b$ 的弱型估计形式代入 $b=\infty$；取代它的是对小值部分的逐点上界。

## 6.4 从一个弱端点估计 Hardy 平均

在 $(0,\infty)$ 上取 Lebesgue 测度，定义 Hardy 平均
$$
Hf(x)=\frac1x\int_0^x|f(u)|\,du .
$$
它在 $L^1+L^\infty$ 上有定义并满足（6.2）。若 $f\in L^1$，则 $Hf(x)\le\|f\|_1/x$，从而 $|\{Hf>t\}|\le\|f\|_1/t$；若 $f\in L^\infty$，则 $Hf(x)\le\|f\|_\infty$。命题 6.2 给出所有 $1<p<\infty$ 的强界。$p=1$ 却不能补进去：取 $f=\mathbf1_{(0,1)}$，$Hf(x)=1$ 于 $0<x\le1$，$Hf(x)=1/x$ 于 $x>1$，故 $Hf\notin L^1$。

这一次还能核对插值得出的界离最佳常数有多远。写 $p'=p/(p-1)$；换元 $u=tx$，由积分形式的 Minkowski 不等式，
$$
\|Hf\|_p
=\left\|\int_0^1 |f(t\,\cdot)|\,dt\right\|_p
\le \int_0^1t^{-1/p}\,dt\,\|f\|_p=p'\|f\|_p .
\tag{6.7}
$$
缩放给出的因子 $t^{-1/p}$ 正是直接估计改善常数的地方。为证最佳性，取 $f_R(u)=u^{-1/p}\mathbf1_{(1,R)}(u)$，$R>1$，则 $\|f_R\|_p^p=\log R$，并且在 $1<x<R$ 有
$$
Hf_R(x)=p'\,x^{-1/p}(1-x^{-1/p'}).
$$
给定 $M>1$，在 $M<x<R$ 下界为 $p'(1-M^{-1/p'})x^{-1/p}$，故
$$
\frac{\|Hf_R\|_p}{\|f_R\|_p}
\ge p'(1-M^{-1/p'})\left(\frac{\log(R/M)}{\log R}\right)^{1/p}.
$$
让 $R\to\infty$ 再让 $M\to\infty$，即知（6.7）的常数不能降低。这里弱型插值先回答了“哪个指数有界”；利用平均的具体结构才算出了最佳常数。

一般的 Marcinkiewicz 形式允许输入、输出的端点指数不同，证明中截断的尺度也需随两个端点调节。可参见 [Bergh 与 Löfström，《Interpolation Spaces》第一章](https://link.springer.com/book/10.1007/978-3-642-66451-9) 和 [Tao 的 $L^p$ 插值讲义](https://terrytao.wordpress.com/2009/03/30/245c-notes-1-interpolation-of-lp-spaces/)；本章只使用已经证明的对角形式和无穷端点。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　一个次线性算子有弱型 $(1,1)$ 常数 $1$、弱型 $(4,4)$ 常数 $2$。对 $p=2$，求（6.5）中令两分子相等的 $\lambda$、插值参数 $\theta$ 和（6.3）的具体范数上界。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　令输入空间为单位质量的单点，取 $Tf(y)=|f|y^{-1/s}$，$0<y<1$，其中 $1\le s<\infty$。证明它是弱型 $(s,s)$ 但不是强型 $(s,s)$。再问：它能否同时满足某个 $b>s$ 的弱型 $(b,b)$？

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　对 $0<a<b$、$f=\mathbf1_{(a,b)}$，分段求 $Hf(x)$ 和 $d_{Hf}(t)$。直接计算 $\sup_{t>0}t\,d_{Hf}(t)$，检查 Hardy 平均的弱型 $(1,1)$ 常数是否可小于 $1$。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　在命题 6.2 中，改令小值分量的输出上界为 $\eta t$（$0<\eta<1$），大值部分则在 $(1-\eta)t$ 作弱型估计。求得到的 $p$ 次幂界，并找使这个具体上界最小的 $\eta$。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　对 $p=2$，取 $f_R(u)=u^{-1/2}\mathbf1_{(1,R)}(u)$。把 $\int (Hf_R)^2$ 分为 $1<x<R$ 和 $R<x<\infty$ 两段直接计算，求 $\|Hf_R\|_2/\|f_R\|_2$ 的极限，与（6.7）比较。

</div>
