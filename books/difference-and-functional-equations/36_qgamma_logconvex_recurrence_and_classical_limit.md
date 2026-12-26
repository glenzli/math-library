# 第三十六章　将整数步递推变形为 q 步尺度：q-Gamma 函数的唯一性与经典极限

第三十二章以对数凸性从递推 $F(x+1)=xF(x)$ 的周期自由度中选出唯一的 Gamma 函数。若把递推因子改为 $[x]_q=(1-q^x)/(1-q)$，$0<q<1$，它在 $q\uparrow1$ 时逐点趋于 $x$，但在固定 $q$ 时远端趋于一个有限常数。是否还能用同一个凸性思想选出唯一的正解？又能否证明有限变形后的解确实回到原 Gamma，而不直接对趋于奇异的无穷乘积取极限？本章给出完整的构造、夹逼唯一性与局部一致极限。

## 36.1　几何级数的实参数推广

固定 $0<q<1$，对 $x>0$ 记

$$
 [x]_q=\frac{1-q^x}{1-q}.
$$

这里 $q^x=\exp(x\log q)$。整数时 $[n]_q=1+q+\cdots+q^{n-1}$；实数时 $[x]_q>0$ 且随 $x$ 严格增加，极限为 $(1-q)^{-1}$。令 $h=-\log q>0$，则

$$
 [x]_q=\frac{1-e^{-hx}}{1-e^{-h}}
 \longrightarrow x\qquad(q\uparrow1).
$$

考虑正函数 $F:(0,\infty)\to(0,\infty)$，满足

$$
 F(x+1)=[x]_q F(x),\qquad F(1)=1.
 \tag{36.1}
$$

正整数值被唯一指定为 $F(n)=\prod_{j=1}^{n-1}[j]_q$。与经典递推相同，两个正解之比必一周期，而任一正解乘上任意在一处取一的正一周期函数仍为正解。因此单靠 (36.1) 无法确定连续自变量的值。

## 36.2　从收敛乘积构造正解

对 $0<a<1$，定义

$$
 (a;q)_N=\prod_{j=0}^{N-1}(1-aq^j),\qquad
 (a;q)_\infty=\prod_{j=0}^{\infty}(1-aq^j),
 \qquad (a;q)_0=1.
$$

该无穷乘积严格正。事实上对 $0\le y<1$，

$$
 0\le-\log(1-y)
   =\int_0^y\frac{dt}{1-t}\le\frac{y}{1-y}.
$$

取 $y=aq^j$，得到绝对收敛以及任意截断长度 $N$ 的明确尾项界

$$
 0\le-\sum_{j=N}^\infty\log(1-aq^j)
 \le\frac{aq^N}{(1-q)(1-aq^N)}.
 \tag{36.2}
$$

因此定义

$$
 \Gamma_q(x)=(1-q)^{1-x}
             \frac{(q;q)_\infty}{(q^x;q)_\infty},\quad x>0 .
 \tag{36.3}
$$

对固定 $q$、任意参数紧区间 $[\alpha,\beta]\subset(0,\infty)$，(36.2) 在 $a=q^x\le q^\alpha$ 时给一致尾项控制。这证明分母取正值且对紧区间连续，并允许用有限乘积以可控制的误差计算。

**定理 36.1（q-Gamma 递推与严格对数凸性）。** (36.3) 满足 (36.1)，且 $g_q(x)=\log\Gamma_q(x)$ 是严格凸函数。

**证明。** $x=1$ 时分子分母相同，故归一化为一。由无穷乘积绝对对数收敛，

$$
 (q^x;q)_\infty=(1-q^x)(q^{x+1};q)_\infty,
$$

代入 (36.3) 得 $\Gamma_q(x+1)/\Gamma_q(x)=(1-q^x)/(1-q)=[x]_q$。另一方面

$$
 g_q(x)=(1-x)\log(1-q)+\log(q;q)_\infty
             -\sum_{j=0}^\infty\log(1-q^{x+j}).
$$

每个求和项的一、二阶导数绝对值分别为

$$
 \frac{|\log q|q^{x+j}}{1-q^{x+j}},
 \qquad\frac{(\log q)^2q^{x+j}}{(1-q^{x+j})^2}.
$$

对 $x\in[\alpha,\beta]$，分母分别至少为 $1-q^\alpha$ 与其平方，故两级导数均由可求和的几何级数一致支配；结合原级数一致收敛，可逐项求导两次。其二阶导数为

$$
 g_q''(x)=(\log q)^2
          \sum_{j=0}^\infty
          \frac{q^{x+j}}{(1-q^{x+j})^2}>0.
 \tag{36.4}
$$

所有项非负且第一项严格正，故严格凸。证毕。

这个证明只在固定 $q$ 时使用几何收敛；涉及 $q\uparrow1$ 时，(36.2) 的常数可能变大，不能未经控制直接使用逐项极限。

## 36.3　用凸性斜率夹住非整数点

令 $g=\log F$，其中 $F$ 为任意满足 (36.1) 的正解且 $g$ 凸。设 $n\ge2$ 为整数，$0<t\le1$。凸函数跨连续小区间的割线斜率单调，给

$$
 g(n)+t\big(g(n)-g(n-1)\big)
 \le g(n+t)
 \le g(n)+t\big(g(n+1)-g(n)\big).
$$

利用递推 $g(x+1)-g(x)=\log[x]_q$ 及 $g(1)=0$，

$$
 \begin{aligned}
 g(n)&=\sum_{j=1}^{n-1}\log[j]_q,\\
 g(n+t)&=g(t)+\sum_{j=0}^{n-1}\log[t+j]_q .
 \end{aligned}
$$

定义两个完全已知的夹逼量

$$
 \begin{aligned}
 L_{q,n}(t)
   &=\sum_{j=1}^{n-1}\log[j]_q
     -\sum_{j=0}^{n-1}\log[t+j]_q+t\log[n-1]_q,\\
 U_{q,n}(t)
   &=\sum_{j=1}^{n-1}\log[j]_q
     -\sum_{j=0}^{n-1}\log[t+j]_q+t\log[n]_q.
 \end{aligned}
 \tag{36.5}
$$

所以 $L_{q,n}(t)\le g(t)\le U_{q,n}(t)$，两端差精确为

$$
 U_{q,n}(t)-L_{q,n}(t)
    =t\log\frac{1-q^n}{1-q^{n-1}}\longrightarrow0
    \qquad(n\to\infty).
 \tag{36.6}
$$

若需量化，$\log(1+y)\le y$ 给

$$
 0\le U_{q,n}(t)-L_{q,n}(t)
 \le t\frac{(1-q)q^{n-1}}{1-q^{n-1}}.
 \tag{36.7}
$$

**定理 36.2（q 版 Bohr–Mollerup 唯一性）。** 若正函数 $F$ 满足 (36.1) 且 $\log F$ 凸，则 $F=\Gamma_q$。

**证明。** 定理36.1 已给一个这样的正解。所有满足条件的 $g=\log F$ 对同一 $t$ 均被 (36.5) 夹住；令 $n\to\infty$ 用 (36.6)，任意两个这样的 $g(t)$ 必相等。故所有正解在 $(0,1]$ 上相同。任取 $x>0$ 可写为 $x=t+k$，$t\in(0,1]$、$k\ge0$ 为整数，通过递推有限次移到基区间，得到在整个定义域上相同。证毕。

这还给出一个不直接依赖无穷乘积的验证方法：计算 (36.5) 可把候选值的对数夹在明确区间内。指数化后相对上、下估计的比值至多 $\exp(U-L)$。

## 36.4　q 趋于一时先用有限 n 再扩大 n

经典 Gamma 函数由第三十二章 Euler 积分构造并证明了同样的对数凸性。记 $g_1=\log\Gamma$，形式上令 $[x]_1=x$，则它同样满足 (36.5) 得到的 $L_{1,n},U_{1,n}$ 夹逼；宽度为 $t\log(n/(n-1))$。

**定理 36.3（经典极限）。** 对每个 $x>0$，

$$
 \lim_{q\uparrow1}\Gamma_q(x)=\Gamma(x).
 \tag{36.8}
$$

**证明。** 先固定 $0<t\le1$ 与整数 $n\ge2$。因为 (36.5) 都是有限个正 $[z]_q$ 的对数和，$[z]_q\to z$ 给

$$
 L_{q,n}(t)\to L_{1,n}(t),\qquad
 U_{q,n}(t)\to U_{1,n}(t).
$$

所以 $\liminf_{q\uparrow1}g_q(t)\ge L_{1,n}(t)$，$\limsup_{q\uparrow1}g_q(t)\le U_{1,n}(t)$。经典 $g_1(t)$ 也在此区间内部或端点，而宽度趋零当 $n\to\infty$。故上下极限都等于 $g_1(t)$，得到基区间的结论。对任意 $x=t+k$，用

$$
 g_q(x)=g_q(t)+\sum_{j=0}^{k-1}\log[t+j]_q
$$

和有限项的极限，得到 $g_q(x)\to g_1(x)$。取指数得结论。证毕。

证明中特意把有限整数 $n$ 固定后先令 $q\uparrow1$，再选更大的 $n$；这避免了把固定 $q$ 的无穷乘积收敛错误地当成接近一时的一致收敛。

## 36.5　局部一致极限不需要额外的乘积估计

实际上定理36.3 的收敛在任意紧区间 $[\alpha,\beta]\subset(0,\infty)$ 上一致。为此给出凸函数的一般论证。对 $\alpha<\beta$，选 $a<\alpha<\beta<b$，且 $a>0$。由已知在 $a,\alpha,\beta,b$ 的逐点收敛，四点的函数值当 $q$ 充分接近一时有共同有限界。对 $\alpha\le x<y\le\beta$，凸性给

$$
 \frac{g_q(\alpha)-g_q(a)}{\alpha-a}
 \le \frac{g_q(y)-g_q(x)}{y-x}
 \le \frac{g_q(b)-g_q(\beta)}{b-\beta}.
$$

两个外端斜率统一有界，故 $g_q$ 在 $[\alpha,\beta]$ 上共享一个 Lipschitz 常数；极限 $g_1$ 也满足同一界。给定误差阈值，先选择足够细的有限网格，使距最近网格点造成的两次 Lipschitz 误差足够小，再在所有这些有限网格点上用逐点收敛控制误差，即得一致收敛。单点紧区间由逐点极限立即得到。

一致收敛也使 $g_q$ 在紧区间统一有界；指数函数在这个有界值域上 Lipschitz，故 $\Gamma_q\to\Gamma$ 局部一致。下一章将借助这个结论研究相应的离散积分和 Beta 概率测度的连续极限。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　几何阶乘。** 取 $q=1/2$，用递推求 $\Gamma_q(2),\Gamma_q(3),\Gamma_q(4),\Gamma_q(5)$ 的准确值。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　无穷乘积截断。** 对 $a=q=1/2$，给出用 $(a;q)_6$ 代替 $(a;q)_\infty$ 时的对数误差上界，并说明近似乘积偏大还是偏小。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　有限夹逼的强度。** 取 $t=q=1/2,n=5$，计算 (36.6) 的准确宽度以及 (36.7) 给出的上界。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　周期自由度不能仅靠连续性去掉。** 对 $\eta\ne0$，证明 $\Gamma_q(x)e^{\eta\sin(2\pi x)}$ 是归一化的连续正解，但不可能在整个 $(0,\infty)$ 上对数凸。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　远端的曲率。** 证明固定 $q<1$ 时 $g_q''(x)\to0$ 当 $x\to\infty$，并给出一个显式几何上界。这与严格凸性是否矛盾？

</div>

[查看本章题解](SOLUTIONS.md#第三十六章)
